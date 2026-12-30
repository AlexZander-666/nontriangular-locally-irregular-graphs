"""Targeted readback only, no graph search or parameter sweep."""
import ast, hashlib, importlib.util, pathlib, sys
P=pathlib.Path
path=P(__file__).with_name('extremal.py')
sha="d6eff19df2001fd60a5dbe8a581385e8135fd11e4317118080d1f45e99b3ecb0"
assert hashlib.sha256(P(path).read_bytes()).hexdigest()==sha
sp=importlib.util.spec_from_file_location("g41_readonly",path)
m=importlib.util.module_from_spec(sp)
sys.modules[sp.name]=m
sp.loader.exec_module(m)
print('Python',sys.version.split()[0],sha)
lines=P(sys.argv[1]).read_text().splitlines()
assert len(lines)==4 and lines[3]=='true'
def verify(n, line, target):
    rows=ast.literal_eval(line)
    b=m.budget(n)
    def top(p,i):return p.s[i-1] if i<=n else 0
    def key(p):return (*(p.u+(0,)*4)[1:4],top(p,b.h+1),top(p,b.h+2))
    selected=[p for p in m.profiles(b) if n!=8 or p.v==2]
    out={key(p):p for p in selected}
    assert len(rows)==len(set(k for k,_ in rows))==len(selected)==len(out)==len(target)
    for k,arr in rows:
        p=out[k]; c=m.IndexedRealizations(p)
        assert tuple(arr)==p.s and c.total==target[k]
        if c.total:
            assert c.rank(c.unrank(0))==0
        try:c.unrank(c.total)
        except IndexError: pass
        else:raise AssertionError('upper endpoint incorrectly accepted')
        print('n',n,'digits',k,'q,D,v',p.q,b.D,p.v,'L',c.total,'upper endpoint rejected')
verify(4,lines[0],{(0,0,0,0,0):1})
verify(5,lines[1],{(1,0,0,0,0):1,(0,0,0,1,0):1})
verify(8,lines[2],{(0,0,0,2,0):1,(0,0,0,0,1):0})
assert m.coefficient((1,1),((0,1,1,1,2),))==2
assert m.coefficient((),())==1
print('two coincident increments retain multiplicity 2; empty target and no factors 1')
assert (4 & 6)==4 and (4 & 6) & ((1<<2)-1)==0
print('third position only, 2-bit words: full intersection 4; low word alone 0')
print('PASS targeted controls')
