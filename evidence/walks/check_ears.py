from collections import Counter
def check(r):
    # X,Y are left and right extra edges even when r=2.
    m=r-1
    F=[None]+[f'f{i}' for i in range(1,r)]
    G=[None]+[f'g{i}' for i in range(1,r-1)]
    edges={F[i]:(i-1,i) for i in range(1,r)}
    edges.update({G[i]:(i-1,i+1) for i in range(1,r-1)})
    edges.update(x=(0,1),y=(m-1,m))
    cases=0
    for marked in edges:
        if r==2:
            cycles=[{marked,e} for e in edges if e!=marked]
        elif marked in G:
            i=G.index(marked)
            prev=['x'] if i==1 else [F[i-1],G[i-1]]
            nex=['y'] if i==m-1 else [G[i+1],F[i+2]]
            cycles=[{marked,F[i],F[i+1]},{marked,*prev,*nex}]
        elif marked in (F[1],'x'):
            cycles=[{F[1],'x'},{marked,G[1],F[2]}]
        elif marked in (F[m],'y'):
            cycles=[{F[m],'y'},{marked,G[m-1],F[m-1]}]
        else:
            i=F.index(marked)
            cycles=[{marked,F[i-1],G[i-1]},{marked,F[i+1],G[i]}]
        assert len(cycles)==2 and cycles[0]&cycles[1]=={marked}
        for cycle in cycles:
            assert 2<=len(cycle)<=5
            deg=Counter(x for e in cycle for x in edges[e])
            assert set(deg.values())=={2} and max(deg)-min(deg)+1==len(deg)
            reached={min(deg)}
            for _ in cycle:
                reached.update([a for e in cycle for a,b in (edges[e],edges[e][::-1]) if b in reached])
            assert reached==set(deg)
            covered=set(cycle)
            ears=[]
            for vertex in [*range(min(deg)-1,-1,-1),*range(max(deg)+1,r)]:
                ear=(F[vertex+1],G[vertex+1]) if vertex<min(deg) else (F[vertex],G[vertex-1])
                assert not covered.intersection(ear)
                covered.update(ear)
                ears.append(ear)
            for e in sorted(set(edges)-covered):
                covered.add(e)
                ears.append((e,))
            assert len(ears)==r-1 and covered==set(edges)
            for ear in ears:
                eardeg=Counter(x for e in ear for x in edges[e])
                x,y=sorted(x for x,count in eardeg.items() if count==1)
                assert x+1==y and x in reached and y in reached
                assert not {v for v,count in eardeg.items() if count==2}.intersection(reached)
                assert any(abs(edges[e][0]-edges[e][1])==1 for e in ear)
                reached.update(eardeg)
            assert reached==set(range(r))
            cases+=1
    return cases
print(sum(check(r) for r in range(2,65)), "choices checked for diagrams r=2,...,64")
