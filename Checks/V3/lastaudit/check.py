"""Independent small arithmetic checks for the lastaudit snapshot. Standard library only."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random

def constants():
    assert 11**50 < 2**173
    assert 65536*50+212480*173 < 800717*50
    assert Fraction(49,2)-2*Fraction(800717,65512)==Fraction(95,1724)
    assert 2*3**11*20**6 < 512**5
    assert 3*8193 < 2**15
    assert 1090**109 * 99**10 < 1089**109 * 100**10
    assert 125**500 < 2**345 * 23**92 * 102**408
    assert 651**500 < 2**191 * 500**500
    assert Fraction(31,100)*424960-131072 > 665
    assert Fraction(309,500)*424960-262144 > 481
    assert 8191*65521-8192*(65512+1) == 15
    assert 9*27*16 < 16**3
    assert 4*(36*68+19)==9868
    print('integer inequalities and exponent slack pass')

def moments():
    def parts(c,side):
        return tuple(sum(x*i**j for i,x in enumerate(c) if side>>i&1) for j in range(3))
    M=1<<32
    cases=0
    for c in product(range(4),repeat=5):
        C,I,J=parts(c,31)
        D=C*J-I*I
        assert D==sum(c[i]*c[j]*(i-j)**2 for i in range(5) for j in range(i))
        assert (D>0)==(sum(x>0 for x in c)>1)
        if C and not D:
            assert c[I//C]==C
        for test in range(32):
            C0,I0,J0=parts(c,31^test)
            C1,I1,J1=parts(c,test)
            S=C0*J1+C1*J0-2*I0*I1
            assert S==D-(C0*J0-I0*I0)-(C1*J1-I1*I1)
            p1,p2,p3=( ((p+M//2)%M)-M//2 for p in (C1*I-I1*C,C1*J-I1*I,C1*J-J1*C))
            if not D:
                assert (S,p1,p2,p3)==(0,0,0,0)
            else:
                assert (C*p2-I*p1,I*p2-J*p1,C1*J-p3)==(D*C1,D*I1,C*J1)
            cases+=1
    print('moment and exact recovery cases', cases)

def tiny_bilinear():
    # Use two block digits over F2, line threshold two, two slope words.
    # Six binary cell digits produce 16 distinct half-set layouts.
    # This checks algebra only, not the asymptotic packing constants.
    F=range(2)
    q=2
    l=2
    s=8
    dim=32
    mod=64
    slopes=[(0,0),(1,1)]
    pts=list(product(F,repeat=2))
    blocks=list(product(pts,repeat=l))
    cells=list(product(F,repeat=6))
    C=dict(zip(blocks, list(combinations(range(6),3))[:16]))
    R={h:tuple(sorted(set(range(6))-set(C[h]))) for h in blocks}
    def idx(i,H):
        return sum(i[d]<<a for a,d in enumerate(H))
    def brow(h):
        return 2*h[0][0]+h[1][0]
    def bcol(h):
        return 2*h[0][1]+h[1][1]
    key={(h,i):(s*brow(h)+idx(i,R[h]),s*bcol(h)+idx(i,C[h])) for h in blocks for i in cells}
    assert len(set(key.values()))==dim**2
    arrays={('x',h):[h] for h in blocks}
    routes=defaultdict(list)
    dupl=0
    for h in blocks:
        for col,sl in enumerate(slopes):
            lines=[tuple((x,y0^((x^x0)*a)) for x in F) for (x0,y0),a in zip(h,sl)]
            expanded=Counter()
            refs=defaultdict(list)
            for mask in product(F,repeat=l):
                sign=(-1)**mask.count(0)
                terms=[L if use else tuple(x for x in L if x!=hi) for hi,L,use in zip(h,lines,mask)]
                if sum(mask)>=2:
                    name=('lines',tuple(lines))
                    arrays[name]=list(product(*terms))
                    refs[name].append(sign)
                else:
                    for x in product(*terms):
                        refs['x',x].append(sign)
            for name,signs in refs.items():
                if len(signs)>1:
                    assert sorted(signs)==[-1,-1,1]
                    dupl+=1
                for sg in signs:
                    routes[name].append((h,col,sg))
                    for hh in arrays[name]:
                        expanded[hh]+=sg
            assert {x:a for x,a in expanded.items() if a}=={h:1}
    for refs in routes.values():
        assert all(len({c for hh,c,sg in refs if hh==h})<=1 for h in blocks)
    rng=Random(15213)
    trials=3
    for trial in range(trials):
        A=[[rng.randrange(mod) for _ in range(dim)] for _ in range(dim)]
        B=[[rng.randrange(mod) for _ in slopes] for _ in range(dim)]
        U=[[rng.randrange(mod) for _ in slopes] for _ in range(dim)]
        out=[[0 for _ in slopes] for _ in range(dim)]
        rev=[[0 for _ in range(dim)] for _ in range(dim)]
        for name,refs in routes.items():
            a={i:sum(A[key[hh,i][0]][key[hh,i][1]] for hh in arrays[name])%mod for i in cells}
            cols={h:col for h,col,sg in refs}
            y=lambda h,i: B[s*bcol(h)+idx(i,C[h])][cols[h]] if h in cols else 0
            g=[[0]*s for _ in range(len(blocks))]
            z={h:g[j] for j,h in enumerate(blocks)}
            for h,col,sg in refs:
                for r in range(s):
                    z[h][r]+=sg*U[s*brow(h)+r][col]
            b={i:sum(y(h,i) for h in blocks) for i in cells}
            w={j:[0]*s for j in blocks}
            adj={i:sum(z[j][idx(i,R[j])] for j in blocks)*b[i] for i in cells}
            for j in blocks:
                for i in cells:
                    w[j][idx(i,R[j])]+=a[i]*b[i]
                for h in blocks:
                    if h==j: continue
                    # Group by i restricted to R_j union C_h, and transpose that same grouping.
                    fixed=set(R[j])|set(C[h])
                    sets=defaultdict(list)
                    for i in cells:
                        sets[tuple(i[d] for d in sorted(fixed))].append(i)
                    for subset in sets.values():
                        i=subset[0]
                        r=idx(i,R[j])
                        w[j][r]-=y(h,i)*sum(a[t] for t in subset)
                        for t in subset:
                            adj[t]-=y(h,i)*z[j][r]
            for h,col,sg in refs:
                for r in range(s):
                    out[s*brow(h)+r][col]+=sg*w[h][r]
            for hh in arrays[name]:
                for i in cells:
                    r,c=key[hh,i]
                    rev[r][c]+=adj[i]
        assert all(out[r][c]%mod==sum(A[r][t]*B[t][c] for t in range(dim))%mod for r in range(dim) for c in range(len(slopes)))
        assert all(rev[r][c]%mod==sum(U[r][t]*B[c][t] for t in range(len(slopes)))%mod for r in range(dim) for c in range(dim))
    print('route, cross terms and transpose over Z/64Z', len(arrays),'arrays,', dupl, 'signed triple references,', trials, 'trials of 32x32x2 and 32x2x32')

def waves():
    rng=Random(549)
    ncases=0
    for H in (2,4,8,16,32,64,128,256):
        B=H*H
        L=H.bit_length()
        for case in range(400):
            n=rng.randrange(1,4*H+2)
            q=[rng.choice((1,2,H//2,H-1,H,H+1,2*H,rng.randrange(1,3*H))) for _ in range(n)]
            if case==0: q=[H+1]*(2*H)
            if case==1: q=[1]*(B+1)
            p=[1]*len(q)
            active=list(range(len(q)))
            total=0
            ans={}
            for turn in range(5*L):
                if not active: break
                cost=0
                count=0
                for i in active:
                    cost+=p[i]
                    count+=1
                    if cost>B//L: break
                sel=active[:count]
                total+=cost
                for i in sel:
                    if p[i]>=q[i]: ans[i]=q[i]
                    elif p[i]==H: ans[i]=H
                    else: p[i]*=2
                active=[i for i in active if i not in ans]
            assert total<=15*B
            kept=0
            for i,qi in enumerate(q):
                assert ans[i]==min(qi,H)
                kept+=ans[i]
                if kept>=B: break
            assert kept<B+H
            ncases+=1
    print('wave budget and resolved prefixes',ncases,'cases')


def exhaustive_pages():
    # Enumerate all unordered triples of nonempty binary boxes on 3 attributes.
    # Equal boxes represent different centers. Simulate the page logic with a
    # direct quota oracle. Store exact rows in reverse order to test the final cut.
    from functools import lru_cache
    from itertools import combinations_with_replacement
    H=2
    B=H*H
    L=H.bit_length()
    bits=tuple(product(range(2),repeat=3))
    family=list(product(((0,),(1,),(0,1)),repeat=3))
    trials=undercount=corrected=empty=0
    for boxes in combinations_with_replacement(family,3):
        direct=Counter(x for box in boxes for x in product(*box))
        for tau in (None,)+bits:
            @lru_cache(maxsize=None)
            def track(z,d,greater):
                if d==3: return ((),) if greater else ()
                suffix=[]
                for y in boxes[z][d]:
                    if not greater and y<tau[d]: continue
                    g=greater or y>tau[d]
                    suffix.extend((y,)+u for u in track(z,d+1,g))
                return tuple(sorted(set(suffix))[:H+1])
            parents=[((),[(z,tau is None) for z in range(3) if track(z,0,tau is None)])]
            blocks=[]
            dropped=set()
            for d in range(3):
                rows=[]
                for pref,states in parents:
                    nxt=defaultdict(list)
                    for z,greater in states:
                        for y in boxes[z][d]:
                            if not greater and y<tau[d]: continue
                            g=greater or y>tau[d]
                            if track(z,d+1,g): nxt[y].append((z,g))
                    for y,targets in sorted(nxt.items()):
                        row=Counter(u for z,g in targets for u in track(z,d+1,g))
                        rows.append((pref+(y,),targets,row))
                p=[1]*len(rows)
                settled={}
                for _ in range(5*L):
                    money=0
                    for i,(pref,targets,row) in enumerate(rows):
                        if i in settled: continue
                        money+=p[i]
                        if len(row)<=p[i]: settled[i]=list(reversed(sorted(row.items())))
                        elif p[i]==H:
                            settled[i]=None
                            for u,c in row.items():
                                if c<direct[pref+u]:
                                    dropped.add(pref+u)
                                    undercount+=1
                        else: p[i]*=2
                        if money>B//L: break
                parents=[]
                mass=0
                for i,(pref,targets,row) in enumerate(rows):
                    if settled[i] is None:
                        parents.append((pref,targets))
                        mass+=H
                    else:
                        blocks.append((pref,settled[i]))
                        mass+=len(settled[i])
                    if mass>=B: break
            out=[]
            for pref,block in sorted(blocks):
                out.extend((pref+u,c) for u,c in block)
                if len(out)>=B: break
            got=sorted(out)[:B]
            want=sorted((x,c) for x,c in direct.items() if tau is None or x>tau)[:B]
            assert got==want, (boxes,tau,got,want)
            if not got: empty+=1
            corrected+=sum(x in dropped for x,c in got)
            trials+=1
    print('boundary and multiplicity exhaustive',trials,'cases,',empty,'empty,',undercount,'provisional undercounts,',corrected,'later returned correctly')
if __name__=='__main__':
    constants()
    moments()
    tiny_bilinear()
    waves()
    exhaustive_pages()
