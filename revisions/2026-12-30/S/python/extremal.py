"""Exact profile, construction and count for task 29. Standard library only.

Vertices are 0-based integers. s[i-1] is the number of vertices of H-degree
i-1. All edge sets here refer to H, the deleted graph, unless called G.
Counting, ranking and isomorphism never run the small-graph test oracle.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product
from math import comb, factorial, gcd, isqrt, prod


def partitions(total):
    """Each decreasing tuple of parts once, including the empty partition."""
    if total == 0:
        yield ()
        return
    # Stack stores the sum left, largest permissible part, and current prefix.
    stack = [(total, total, ())]
    while stack:
        left, cap, parts = stack.pop()
        if left == 0:
            yield parts
        else:
            for j in range(1, min(cap, left) + 1):
                stack.append((left - j, j, parts + (j,)))


def restricted_deficits(q, width, v, c):
    """All weight-q candidates after the proved support restriction.

    u_4=1 forces v=0 and positive slack c. For v=2 the only possible
    vector is q_0 e_1. Coordinates are never sorted by multiplicity.
    """
    if v == 2:
        yield (q,) + (0,)*(width-1)
        return
    for z4 in range(1+int(width>=4 and v==0 and c>0 and q>=4)):
        rest = q-4*z4
        for z3 in range((rest//3 if width>=3 else 0)+1):
            rem = rest-3*z3
            for z2 in range((rem//2 if width>=2 else 0)+1):
                yield (rem-2*z2,z2,z3,z4)[:width] + (0,)*max(width-4,0)


def cut(h, t, u):
    return (t + sum(u)) ** 2 - h*t - sum(x*(x+j) for j, x in enumerate(u, 1))


@dataclass(frozen=True)
class Budget:
    n: int
    h: int
    t: int
    D: int
    B: int
    q0: int
    eps: int
    I: int
    c: int


def budget(n):
    if n < 3:
        raise ValueError('n must be at least 3')
    h = (isqrt(8*n+1) - 1) // 2
    if h*(h+1)//2 < n:
        h += 1
    t = n - h*(h-1)//2
    D = h-t
    if D == 0 and n != 3:
        raise ValueError('triangular order outside task (except n=3 control)')
    B = h*(h-1)*(h-2)//3 + (h-1)*t
    # For the scalar minimum ONLY, compress any part j>=3 into 1 and
    # 2. A minimum with higher support would yield one with b>0.
    for q in range(D+1):
        one = (2*t-1)*q-t*D
        other = any(one + 2*y*(q-t-2*y) >= 0 for y in range(1,q//2+1))
        if one>=0 or other:
            eps = int((B+q)%2==0 and not other and one>0)
            I = (B+q+1)//2 + eps
            return Budget(n,h,t,D,B,q,eps,I,2*I-B-q)
    raise ArithmeticError('F(D e_1) must be nonnegative')


@dataclass(frozen=True)
class Profile:
    u: tuple
    q: int
    v: int
    F: int
    s: tuple

    def active(self):
        # Empty/full classes induce no cross edges. No degree renumbering.
        return tuple((i,z,i-z) for i,z in enumerate(self.s,1) if 0 < z < i)


def profiles(b):
    """Numerical filters only. A profile can still have zero coefficient."""
    n,h,t = b.n,b.h,b.t
    for v in range(b.c+1):
        q = b.q0 + b.c - v
        for u in restricted_deficits(q, h-1, v, b.c):
            if any(x>h-j for j,x in enumerate(u,1)):
                continue
            F = cut(h,t,u)
            if F < v or (F-v)%2:
                continue
            X = t + sum(u)
            tops = (((X,0,0),), ((X-1,1,0),), ((X-2,2,0),(X-1,0,1)))[v]
            for top in tops:
                if any(y<0 or y>h+a or (h+a>n and y) for a,y in enumerate(top)):
                    continue
                low = tuple(i-u[h-i-1] for i in range(1,h))
                s = (low + top + (0,)*max(0,n-h-2))[:n]
                assert sum(s)==n and sum(k*z for k,z in enumerate(s))==2*b.I
                p = Profile(u,q,v,F,s)
                assert len(p.active()) <= 5
                yield p


def conjugacy_size(parts):
    counts = Counter(parts)
    centralizer = prod((a**m)*factorial(m) for a,m in counts.items())
    return factorial(sum(parts)) // centralizer


def cycle_data(active, types):
    """Each cycle gets a variable for degree PER vertex, not degree sum."""
    if len(types) != len(active):
        raise ValueError('wrong number of types')
    cycles = []
    for (i,z,d),parts in zip(active,types):
        if sum(parts) != z or any(a<=0 for a in parts):
            raise ValueError('bad cycle type')
        cycles.extend((i,a,d) for a in parts)
    factors = []
    for u,v in combinations(range(len(cycles)),2):
        i,a,_ = cycles[u]
        k,b,_ = cycles[v]
        if i != k:
            g = gcd(a,b)
            factors.append((u,v,b//g,a//g,g))
    return tuple(d for _,_,d in cycles), tuple(factors)


def coefficient(target, factors, *, keep=False):
    """Multiply factors from the right. Discard states that cannot extend.

    Optional suffix tables support random access at the identity. No graph
    objects are stored by the recurrence, only exponent vectors and integers.
    """
    capacity = [0]*len(target)
    for u,v,x,y,g in factors:
        capacity[u] += g*x
        capacity[v] += g*y
    if any(d<0 or d>cap for d,cap in zip(target,capacity)):
        return (0, None) if keep else 0
    dp = {(0,)*len(target): 1}
    tables = [dp] if keep else None
    for u,v,x,y,g in reversed(factors):
        capacity[u] -= g*x
        capacity[v] -= g*y
        fresh = {}
        for a,w in dp.items():
            lo = max(0, (target[u]-a[u]-capacity[u]+x-1)//x,
                         (target[v]-a[v]-capacity[v]+y-1)//y)
            hi = min(g, (target[u]-a[u])//x, (target[v]-a[v])//y)
            for z in range(lo,hi+1):
                b = list(a)
                b[u] += x*z
                b[v] += y*z
                b = tuple(b)
                fresh[b] = fresh.get(b,0) + w*comb(g,z)
        dp = fresh
        if keep:
            tables.append(dp)
        if not dp:
            return (0,None) if keep else 0
    value = dp.get(target,0)
    return (value,tuple(reversed(tables))) if keep else value


def fixed(active, types):
    return coefficient(*cycle_data(active,types))


def type_terms(active):
    """Yield types, conjugacy multiplicity, number fixed (zeros included)."""
    for types in product(*(partitions(z) for _,z,_ in active)):
        weight = prod(conjugacy_size(p) for p in types)
        yield types, weight, fixed(active,types)


def count(active):
    order = prod(factorial(z) for _,z,_ in active)
    total = mass = 0
    for _,w,f in type_terms(active):
        mass += w
        total += w*f
    assert mass == order and total % order == 0
    return total//order


def unlabeled(n):
    return sum(count(p.active()) for p in profiles(budget(n)))


def partition_from_sizes(s):
    start = 0
    out = []
    for z in s:
        out.append(tuple(range(start,start+z)))
        start += z
    return tuple(out)


def edge(x,y):
    if x==y:
        raise ValueError('loop')
    return (x,y) if x<y else (y,x)


def invert(n,H):
    return frozenset(combinations(range(n),2)).difference(H)


def degree_groups(n,H):
    groups = [[] for _ in range(n)]
    d = [0]*n
    for u,v in H:
        if not (0 <= u < v < n):
            raise ValueError('edges must have ordered, distinct endpoints in range')
        d[u] += 1
        d[v] += 1
    for u,deg in enumerate(d):
        groups[deg].append(u)
    return tuple(map(tuple,groups))


class CrossIndex:
    """Binary factor index for individually labelled cross-edge choices."""
    def __init__(self, active, groups):
        labels = tuple(v for i,_,_ in active for v in groups[i-1])
        self.target, factors = cycle_data(active,tuple((1,)*z for _,z,d in active))
        self.bits = tuple((u,v,edge(labels[u],labels[v])) for u,v,_,_,_ in factors)
        self.total, self.tables = coefficient(self.target,factors,keep=True)

    def unrank(self,index):
        if not 0 <= index < self.total:
            raise IndexError('no realization at this index')
        H = set()
        left = list(self.target)
        for j,(u,v,e) in enumerate(self.bits):
            omit = self.tables[j+1].get(tuple(left),0)
            if index >= omit:
                index -= omit
                left[u] -= 1
                left[v] -= 1
                H.add(e)
        assert not any(left) and index==0
        return frozenset(H)

    def rank(self,H):
        H = frozenset(H)
        if not self.total or not H <= {e for _,_,e in self.bits}:
            raise ValueError('forbidden pair or infeasible demands')
        left = list(self.target)
        rank = 0
        for j,(u,v,e) in enumerate(self.bits):
            if e in H:
                rank += self.tables[j+1].get(tuple(left),0)
                left[u] -= 1
                left[v] -= 1
        if any(left):
            raise ValueError('individual demands disagree')
        assert 0 <= rank < self.total
        return rank


class IndexedRealizations:
    """Each admissible H on the fixed ordered degree classes has one integer index."""
    def __init__(self, profile):
        self.profile = profile
        groups = self.groups = partition_from_sizes(profile.s)
        self.forced = frozenset(e for C in groups for e in combinations(C,2))
        self.cross = CrossIndex(profile.active(),groups)
        self.total = self.cross.total

    def unrank(self,index):
        return self.forced | self.cross.unrank(index)

    def rank(self,H):
        H = frozenset(H)
        if not self.forced <= H or degree_groups(len(self.profile.s),H)!=self.groups:
            raise ValueError('degree classes or mandatory cliques disagree')
        return self.cross.rank(H-self.forced)


def encode(n,H):
    """Transport an H on arbitrary labels to the ordered class labels."""
    H = frozenset(H)
    groups = degree_groups(n,H)
    s = tuple(map(len,groups))
    p = next((p for p in profiles(budget(n)) if p.s==s),None)
    if p is None:
        raise ValueError('profile outside budget')
    transport = {v:k for k,v in enumerate(v for C in groups for v in C)}
    K = frozenset(edge(transport[x],transport[y]) for x,y in H)
    return p,IndexedRealizations(p).rank(K),transport


def simultaneous_map(P,Q,E,F,pins=()):
    """A class-preserving isomorphism, or None. P,Q specify ordered classes.

    P and Q contain nonnegative integer vertex labels; E,F are simple edge
    sets of ordered pairs. Pins are pairs (source,target) required to hold
    simultaneously. Only partial maps are tabulated, never a list of full
    permutations. Original labels are returned in the witness.
    """
    if tuple(map(len,P)) != tuple(map(len,Q)):
        return None
    X = tuple(x for g in P for x in g)
    Y = tuple(y for g in Q for y in g)
    if len(set(X)) != len(X) or len(set(Y)) != len(Y):
        raise ValueError('not a partition')
    A = {x:set() for x in X}
    B = {y:set() for y in Y}
    for M,G in ((A,E),(B,F)):
        for x,y in G:
            if not (x < y and x in M and y in M):
                raise ValueError('invalid edge')
            M[x].add(y)
            M[y].add(x)
    col = {x:i for i,g in enumerate(P) for x in g}
    tar = {y:i for i,g in enumerate(Q) for y in g}
    req = {}
    inv = {}
    for x,y in pins:
        if (x not in col or y not in tar or col[x]!=tar[y]
                or req.get(x,y)!=y or inv.get(y,x)!=x):
            return None
        req[x] = y
        inv[y] = x
    for k,(x,y) in enumerate(req.items(),len(P)):
        col[x] = tar[y] = k

    # Joint color refinement, preserving the original classes and any pins.
    while True:
        colors = {}
        def refine(N,C):
            ans = {}
            for v in N:
                key = (C[v],tuple(sorted(C[w] for w in N[v])))
                ans[v] = colors.setdefault(key,len(colors))
            return ans
        ca,cb = refine(A,col),refine(B,tar)
        if Counter(ca.values()) != Counter(cb.values()):
            return None
        stable = len(colors)==len(set(col.values()))
        col,tar = ca,cb
        if stable:
            break
    cells = [[] for _ in colors]
    images = [[] for _ in colors]
    for x in X:
        cells[col[x]].append(x)
    for y in Y:
        images[tar[y]].append(y)

    fixed_map = {}
    parts = [[],[],[]]
    turn = 0
    for domain,codomain in zip(cells,images):
        if len(domain)==1:
            fixed_map[domain[0]] = codomain[0]
        else:
            for x in domain:
                parts[turn].append(x)
                turn = (turn+1)%3
    def fits(R,S):
        return all(y!=w and ((z in A[x])==(w in B[y]))
                   for x,y in R for z,w in S)
    def verify(mapping):
        return (len(mapping)==len(X) and len(set(mapping.values()))==len(Y)
                and all(tar[mapping[x]]==col[x] for x in X)
                and all(mapping[x]==y for x,y in req.items())
                and {edge(mapping[x],mapping[y]) for x,y in E}==set(F))
    # At most one pair of nonsingletons: the two members have identical
    # adjacency to every singleton. Their internal adjacency is also forced.
    if sum(map(len,parts))<=2:
        out = {x:y for C,D in zip(cells,images) for x,y in zip(C,D)}
        return out if verify(out) else None
    fixed_pairs = tuple(fixed_map.items())
    if any((z in A[x])!=(w in B[y]) for (x,y),(z,w) in combinations(fixed_pairs,2)):
        return None
    tables = []
    for piece in parts:
        partial = [()]
        for x in piece:
            partial = [M+((x,y),) for M in partial for y in images[col[x]]
                       if fits(((x,y),),M) and fits(((x,y),),fixed_pairs)]
            if not partial:
                return None
        tables.append(partial)

    # The third table is queried by intersections of compatibility bit sets.
    # There is no loop over triples of local maps.
    left,right,third = sorted(tables,key=len)
    def masks(table):
        return [sum(1<<i for i,Z in enumerate(third) if fits(M,Z)) for M in table]
    lm,rm = masks(left),masks(right)
    for i,L in enumerate(left):
        for j,R in enumerate(right):
            if not fits(L,R):
                continue
            common = lm[i] & rm[j]
            if common:
                k = (common & -common).bit_length()-1
                witness = dict(fixed_pairs+L+R+third[k])
                assert verify(witness)
                return witness
    return None


def isomorphism(n,H,K):
    """Find an isomorphism of complements (equivalently of original graphs)."""
    H,K = frozenset(H),frozenset(K)
    P,Q = degree_groups(n,H),degree_groups(n,K)
    if tuple(map(len,P)) != tuple(map(len,Q)):
        return None
    pins = []
    for i,(C,D) in enumerate(zip(P,Q),1):
        if len(C)==i:
            # A saturated clique has no external neighbors. Use a fixed
            # pairing. The extra clique check also handles arbitrary inputs.
            a = all(e in H for e in combinations(C,2))
            b = all(e in K for e in combinations(D,2))
            if a != b:
                return None
            if a:
                pins.extend(zip(C,D))
    return simultaneous_map(P,Q,H,K,pins)


def summary(n):
    b = budget(n)
    num = labeled = 0
    for p in profiles(b):
        a = p.active()
        realized = fixed(a,tuple((1,)*z for i,z,d in a))
        if realized:
            num += count(a)
            labeled += factorial(n)//prod(factorial(z) for z in p.s)*realized
    return dict(n=n,deleted=b.I,maximum=comb(n,2)-b.I,labeled=labeled,unlabeled=num)


if __name__=='__main__':
    import sys,json
    for arg in sys.argv[1:]:
        print(json.dumps(summary(int(arg)),sort_keys=True))
