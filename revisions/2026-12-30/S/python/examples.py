"""G41, exact examples from the identified edition. No graph search."""
from dataclasses import astuple
from hashlib import sha256
from math import prod, factorial, comb
from pathlib import Path
import runpy,sys
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
source=Path(__file__).with_name('extremal.py')
assert sha256(source.read_bytes()).hexdigest()=='d6eff19df2001fd60a5dbe8a581385e8135fd11e4317118080d1f45e99b3ecb0'
E=runpy.run_path(str(source))
print(sys.version.split()[0], source.name)
expected={
  3:(2,2,0,2,0,0,1,0), # triangular control only
  4:(3,1,2,4,2,0,3,0), 5:(3,2,1,6,1,0,4,1),
  8:(4,2,2,14,2,1,9,2), 9:(4,3,1,17,1,1,10,2)}
for n,row in expected.items():
    b=E['budget'](n)
    assert astuple(b)==(n,*row)
    print('n,h,t,D,B,q0,eps,I,c',astuple(b))
F=[E['cut'](4,2,u) for u in [(0,0),(1,0),(0,1),(2,0)]]
assert F==[-4,-1,-2,2]
print('F(8)',F)
assert (17+1+1)//2==9 and E['budget'](9).I==10
rows={
 3:{(1,2,0):(0,0,0,1,3)},
 4:{(1,0,3,0):(2,0,0,1,4)},
 5:{(0,2,3,0,0):(2,0,0,1,10),(1,1,2,1,0):(1,1,1,1,60)},
 8:{(1,2,1,2,2,0,0,0):(2,2,2,1,0),(1,2,1,3,0,1,0,0):(2,2,2,0,0)}}
for n,controls in rows.items():
    b=E['budget'](n)
    seen=set()
    for p in E['profiles'](b):
        if n==8 and p.v!=2:
            continue
        assert p.s not in seen
        seen.add(p.s)
        q,v,f,L,alloc=controls[p.s]
        assert (p.q,p.v,p.F)==(q,v,f)
        assert sum(p.s)==n and sum(i*x for i,x in enumerate(p.s))==2*b.I
        a=p.active()
        m=sum(z for i,z,d in a)
        k=max(0,b.h-5)
        assert p.s[:k]==tuple(range(1,k+1)) and m+k*(k+1)//2<=n
        X=E['IndexedRealizations'](p)
        assert X.total==L
        print('s',p.s,'u',p.u,'q,v,F',q,v,f,'(i,s_i,d_i)',a,'m,L',m,L)
        if n==8:
            expected8=(((3,1,2),(4,2,2),(5,2,3)),3) if L else (((3,1,2),(4,3,1),(6,1,5)),4)
            assert (a,m-a[-1][1])==expected8
            print('highest available',m-a[-1][1])
        else:
            assert factorial(n)//prod(map(factorial,p.s))*L==alloc
            print('labelled',alloc)
        try: X.unrank(L)
        except IndexError: print('index',L,'rejected')
        else: raise AssertionError('right endpoint accepted')
        if L==0: continue
        H=X.unrank(0)
        assert X.rank(H)==0 and len(H)==b.I
        deg=[sum(i in e for e in H) for i in range(n)]
        assert tuple(deg.count(i) for i in range(n))==p.s
        assert all(deg[i]!=deg[j] or (i,j) in H for i in range(n) for j in range(i+1,n))
        print('rank=0 H',sorted(H))
        if n==5:
            R={(n-1-j,n-1-i) for i,j in H}
            pr,r,pi=E['encode'](n,R)
            assert pr==p and r==0 and sorted(pi.values())==list(range(n))
            assert {tuple(sorted((pi[i],pi[j]))) for i,j in R}==H
            print('reversed allocation -> prescribed', [pi[i] for i in range(n)])
    assert seen==controls.keys()
    if n!=8:
        out=E['summary'](n)
        assert (out['maximum'],out['labeled'],out['unlabeled'])=={3:(2,3,1),4:(3,4,1),5:(6,70,2)}[n]
        print(out)
# Single pair. Restrict a table to its own query.
r,t=E['coefficient']((1,1),((0,1,1,1,1),),keep=True)
assert (r,t[0])==(1,{(1,1):1}) and E['coefficient']((0,0),((0,1,1,1,1),))==1
print('single pair',t)
# Joint map. A, B, C are the consecutive pairs of labels.
P=((0,1),(2,3),(4,5))
A={(0,2),(1,3),(2,4),(3,5)}
B={(0,2),(1,3),(2,5),(3,4)}
def pinned(q): return E['simultaneous_map'](P,P,A,B,[(i,i) for i in q])
assert pinned([0,1,4,5]) is None
f=pinned([0,1])
assert [f[i] for i in range(6)]==[0,1,2,3,5,4]
print('pinned A,C rejected, pinned A',[f[i] for i in range(6)])
# Formal blocks only. Distinct tags separate sides, not degree-class labels.
def block(d):
    return E['cycle_data'](((1,4,1),(2,2,d)),((4,),(2,)))
assert block(2)==((1,2),((0,1,1,2,2),))
coeff=[E['coefficient'](*block(d)) for d in [2,1]]
assert coeff==[2,0]
print('lengths 4,2',block(2),coeff)
A=((1,2,1),(2,2,1))
id2,swap=(1,1),(2,)
fixed=[E['fixed'](A,t) for t in [(id2,id2),(swap,id2),(id2,swap),(swap,swap)]]
assert comb(4,2)==6 and fixed==[2,0,0,2] and E['count'](A)==1
print('2x2',fixed,'average',sum(fixed)//4)
# First h with nonempty guaranteed prefix. Synthetic arrays test only the raw lemma.
for full in (True,False):
    s=(int(full),0,0,3,4,5,4-int(full))+(0,)*9
    assert sum(s)==16 and all(0<=z<=i for i,z in enumerate(s,1))
    active=[i for i,z in enumerate(s,1) if 0<z<i]
    m=sum(s[i-1] for i in active)
    assert active==[4,5,6,7] and (m+1<=16)==full
    print('raw array only h=6 first class',s[0],'m',m,'m+T_1<=16',m+1<=16)
print('PASS')
