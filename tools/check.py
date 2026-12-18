"""Validate release contents and run finite examples. Lean is a separate replay."""
from pathlib import Path
from html.parser import HTMLParser
from hashlib import sha256
from urllib.parse import unquote
import re
import sys
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[1]

def verify_hashes():
    for manifest in [ROOT/'SHA256SUMS',*list((ROOT/'evidence').glob('*/SHA256SUMS'))]:
        for line in manifest.read_text().splitlines():
            digest,name=line.split('  ',1)
            p=(manifest.parent/name).resolve()
            if not p.is_relative_to(ROOT) or sha256(p.read_bytes()).hexdigest()!=digest:
                raise ValueError(f'Unexpected release file {name}')

def check_link(file, target):
    if target.startswith(('http://','https://','#','mailto:')):
        return
    dest=(file.parent/unquote(target.split('#')[0])).resolve()
    if not dest.is_relative_to(ROOT) or not dest.exists():
        raise ValueError(f'{file.name} links to {target}')

class Links(HTMLParser):
    def handle_starttag(self,tag,attrs):
        for attr,url in attrs:
            if attr in ('href','src'):
                check_link(ROOT/'index.html',url)

def check_links():
    Links().feed((ROOT/'index.html').read_text())
    for f in [ROOT/'README.md',ROOT/'EVIDENCE.md',*(ROOT/'evidence').glob('*/*.md')]:
        for u in re.findall(r'\]\(([^)\n]+)\)',f.read_text()):
            if re.search(r'\.(?:pdf|py|md|lean|txt|html|tex|sh)(#.*)?$|/$',u):
                check_link(f,u)

def run(path,*args, expected=None, stdin=None):
    f=ROOT/path
    flags='-BS' if f.stem in {'joint','check_sample','check_switch','check_examples','check_anchor','check_layout','check_diagonal','check_contract'} else '-IBS'
    result=subprocess.run([sys.executable,flags,f.name,*args],cwd=f.parent,text=True,capture_output=True,input=stdin)
    if result.returncode:
        raise SystemExit(result.stderr or result.stdout or f'{path} failed')
    if expected and expected not in result.stdout:
        raise SystemExit(f'{path} did not reproduce {expected}')
    print('OK',path)
    return result.stdout

if __name__=='__main__':
    if not __debug__:raise SystemExit("Use Python without -O or -OO")
    verify_hashes()
    check_links()
    run('evidence/saving/replay.py',expected='Source hashes and arithmetic certificates agree')
    for name in ['check_main','check_time','check_sample']:
        run('manuscripts/selection/code/'+name+'.py')
    run('evidence/restrictions/safe_deletions.py',expected='net forecast 6/5 net actual -21/5')
    run('evidence/restrictions/sale_certificate.py',expected='13/28')
    run('evidence/bitrades/bitrade_checks.py','--full',expected='5 2 closed words per side 14400')
    run('evidence/vice/certificate.py',expected='29.744')
    run('evidence/games/checks/verify_game.py',expected='gain 3/699700')
    run('evidence/games/checks/any_discount.py')
    with tempfile.TemporaryDirectory() as directory:
        rebuilt=Path(directory)/'table.json'
        run('evidence/games/checks/compile_game.py','--export',str(rebuilt))
        if rebuilt.read_bytes() != (ROOT/'evidence/games/checks/two-people.json').read_bytes():
            raise ValueError('Regenerated game differs from the included table')
    for case in ('agendas','angles','disposal','individual','mixtures','rights_ratio','subdivision_frontier'):
        run('evidence/gains/check_'+case+'.py')
    for case in ('baseline','tomorrow','duration','calendar','hazard'):
        name='saving_certificate' if case=='baseline' else case+'_check'
        actual=run('evidence/patience/'+name+'.py')
        saved=(ROOT/'evidence/patience'/(case+'-verified.txt')).read_text()
        if actual!=saved:
            raise ValueError(f'Patience {case} check differs from the recorded result')
    for script,log in [('task_graph_check','original'),('independent','independent'),
                      ('population','population'),('targets','targets')]:
        actual=run('evidence/prize/code/'+script+'.py')
        saved=(ROOT/'evidence/prize/code'/(log+'-run.txt')).read_text()
        if actual!=saved:
            raise ValueError(f'Reward calculation differs for {script}')
    run('evidence/dilemma/check_thresholds.py',expected='minimum is 217')
    run('evidence/dilemma/check_example.py',expected='payoff 141/50')
    run('evidence/forecasts/code/check_examples.py',expected='Both opening records')
    run('evidence/forecasts/code/forecast.py',expected='52/3')
    run('evidence/prices/code/verify_competition.py',expected='linear derivative bound passed')
    run('evidence/prices/code/price_table.py',expected='82.3657%')
    for name in ('check_policies','check_switch','check_three_quarters'):
        run('evidence/order/code/'+name+'.py')
    for name in ('check_ears','check_signs','check_bridge'):
        actual=run('evidence/walks/'+name+'.py')
        if actual!=(ROOT/'evidence/walks'/(name+'.out')).read_text():
            raise ValueError(f'Walk check differs for {name}')
    for folder in ('vertices','layers','fourth'):
        for f in sorted((ROOT/'evidence'/folder/'code').glob('check_*.py')):
            run(str(f.relative_to(ROOT)))
    for folder,script,reference in (
        ('count','check_soft','check_soft.txt'),
        ('count','check_strict','check_strict.txt'),
        ('count','lattice','lattice.txt'),
        ('count','switch_independent','switch_independent.txt'),
        ('count','verify_transfer','verify_transfer.txt'),
        ('count','verify_volume','verify_volume.txt'),
        ('bubble','check_bubble','check_bubble.txt'),
        ('bubble','check_glue','check_glue.txt'),
        ('ranges','ten_ranges','ten-ranges.txt'),
        ('willpower','checks','checks.txt'),
        ('willpower','joint','joint.txt'),
        ('curvature','check','check.txt'),
        ('colors','slim','slim-check.txt'),
        ('colors','replay_signed','signed-results.txt'),
        ('hiring','small','small.txt'),
        ('hiring','extremes','extremes.txt'),
        ('hiring','tail','check.txt'),
        ('hiring','independent_tail','independent-tail.txt'),
    ):
        directory=ROOT/'evidence'/folder
        data=(directory/'trace.big').read_text() if script in ('tail','independent_tail') else None
        actual=run(f'evidence/{folder}/{script}.py',stdin=data)
        expected=(directory/reference).read_text()
        if actual!=expected:
            raise ValueError(f'Unexpected output from {folder}/{script}.py')
    print('File hashes, links and examples agree. See EVIDENCE.md for the formal proofs.')
