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

def run(path,*args, expected=None):
    f=ROOT/path
    flags='-BS' if f.stem=='check_sample' else '-IBS'
    result=subprocess.run([sys.executable,flags,f.name,*args],cwd=f.parent,text=True,capture_output=True)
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
    print('Release files and examples agree. Lean replay is separate. See EVIDENCE.md.')
