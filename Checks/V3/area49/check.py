"""Independent algebra and finite checks. No input files or large-field instance required."""
from itertools import combinations, product
from collections import Counter, defaultdict
from fractions import Fraction
import json
import numpy as np


def constants():
    c,g,q,e,power=65512,424960,65536,800717,2048
    assert 1090**109*99**10 < 1089**109*100**10
    assert 109*Fraction(23,250)-10==Fraction(7,250)>Fraction(99,8192**2)
    assert 8193**8192<3*8192**8192 and 3*8193<2**15
    assert 2*3**11*20**6<512**5
    assert 8191*65521-8192*(c+1)==15
    assert 125**500 < 2**345*23**92*102**408
    assert 11*151**2 > 500**2 and 651**500 < 500**500*2**191
    assert 11**50 < 2**173 and q*100+g*173<100*e
    assert (31*g-200*q)==66560 and 2**665>=2*(1+g)
    assert (309*g-2000*q)==240640 and g+1<=2**19
    assert 49*c-4*e==7220 and g<7*c and 30*g<2000*c
    # bit_length(m-1) with 0 representing m = 1.
    boundary=sorted({max(0,c*i+d) for i in [0,1,2,2047,2048,2049,4095,4096,4097,10**8]
                     for d in [-1,0,1]})
    for h in boundary:
        l=max(1,(h+c-1)//c)
        t=(l+power-1)//power
        assert h<=l*c<=h+c and l<=power*t<l+power
        assert 2000*c*t<=h+c*(power+1)
    assert all((a*638+1).bit_length()==13 for a in (7,8)) and 2*((49*13+1)//2)==638
    for w in range(32,513):
        p=(49*w+1)//2
        T=(2**w-2-(3*p*p+10*p+7))//(p+2)
        k=T+2*p+3
        N=k+2*p+k+2*p+1+p*(k+p-1)
        assert T>0 and N==(p+2)*T+3*p*p+10*p+7 and (N+1).bit_length()==w
    return dict(probe_bit_lengths=len(boundary),pressure_widths=481,
                layout_deletion_margin_times_100=66560,weight_margin_times_500=240640,
                clock_slack=str(Fraction(49,2)-2*Fraction(e,c)))


def kron(m,n):
    z=np.ones((1,1),dtype=np.int64)
    for _ in range(n):
        z=np.kron(z,m)
    return z


def layouts(p,g):
    axes=set(range(g))
    pts=np.array(list(product(range(p),repeat=g)))
    K=np.eye(p,dtype=np.int64)
    K[0]=1
    L=K.copy()
    L[0,1:]=-1
    assert (K@L==np.eye(p)).all() and (L@K==np.eye(p)).all()
    keep=(pts==0).sum(axis=1)>=(23*g+249)//250
    S=kron(K,g)[keep]
    retained=pts[keep]
    halves=[frozenset(F) for F in combinations(range(g),g//2)]
    diff=[B-A for B in halves for A in halves if B!=A]
    requests=[frozenset(axes-F) for F in halves]+halves+diff
    # Three additional occurrences exercise a repeated scalar and a nested slice.
    requests += [frozenset(axes)]*2+[halves[0]]
    def ix(F,seq):
        z=np.zeros(len(seq),dtype=np.int64)
        for i in sorted(F):
            z=p*z+seq[:,i]
        return z
    maps={}
    left=[]
    via=np.zeros((len(S),sum(p**(g-len(F)) for F in requests)),dtype=np.int64)
    drop=via.copy()
    off=0
    for F in requests:
        j=np.flatnonzero(np.all(retained[:,sorted(F)]==0,axis=1))
        inv=kron(L,g-len(F))
        recovered=inv@S[j]
        true=np.eye(len(j),dtype=np.int64)[:,ix(axes-F,pts)]
        assert np.array_equal(true,recovered)
        maps[F]=recovered
        via[j,off:off+len(j)]+=inv.T
        # Negative control. Replacing a shared contribution loses earlier occurrences.
        drop[j,:]=0
        drop[j,off:off+len(j)]+=inv.T
        left.append(true.T)
        off+=len(j)
    direct=np.concatenate(left,axis=1)
    assert np.array_equal(S.T@via,direct)
    overwrite=int(np.count_nonzero(S.T@drop-direct))
    assert overwrite
    for B,A in product(halves,repeat=2):
        if A==B:
            continue
        F=B-A
        row=axes-B
        representatives=pts[(pts[:,sorted(F)]==0).all(axis=1)]
        # Row and vector indices for each compatible u. Impossible pairs stay zero.
        joint=ix(row,representatives)*p**len(A)+ix(A,representatives)
        correction=np.zeros((len(pts),len(pts)),dtype=np.int64)
        correction[joint]=maps[F]
        ref=np.eye(len(pts),dtype=np.int64)[:,ix(row,pts)*p**len(A)+ix(A,pts)]
        assert np.array_equal(correction,ref)
    result=dict(p=p,g=g,arrays_in_basis=len(pts),requests=len(requests),distinct=len(set(requests)),
                ports=off,retained=len(S),ordered_pairs=len(diff),
                transpose_errors_if_overwriting=overwrite)
    return result,(halves,maps,pts,ix)


def circuit(fixture):
    # q=2, l=2, block threshold 2, words 00 and 11. Cell alphabet 2 and six digits.
    # A finite identity test only. The asymptotic scan cost conditions do not apply.
    halves,maps,pts,ix=fixture
    q,l,s,m,g=2,2,8,2,6
    axes=set(range(g))
    blocks=list(product(range(q*q),repeat=l))
    Q=len(blocks)
    D=q**l*s
    C=halves[:Q]
    R=[frozenset(axes-B) for B in C]
    M_R=np.array([maps[T] for T in R])
    M_C=np.array([maps[T] for T in C])
    # A point is indexed by 2*x+y. A line is indexed by 4+2*slope+intercept.
    def rowcol(h):
        a,b=blocks[h]
        return (a//2*2+b//2)*s,(a%2*2+b%2)*s
    def line(j,t):
        return 4+2*t+(j%2 ^ ((j//2)*t))
    def support(j):
        if j<4:
            return [j]
        return [u for u in range(4) if line(u,(j-4)//2)==j]
    terms=[]
    for h,H in enumerate(blocks):
        for t in range(m):
            for use in product([True,False],repeat=l):
                a=tuple(line(j,t) if good else j^(2+t) for j,good in zip(H,use))
                sign=(-1)**use.count(False)
                options=[[j] for j in a] if all(use) else [support(j) for j in a]
                for obj in product(*options):
                    terms.append((h,t,obj,sign))
    store=sorted(set(blocks)|{u for _,_,u,_ in terms})
    size=len(store)
    mix=np.zeros((size,Q),dtype=np.int64)
    for o,obj in enumerate(store):
        for coeff in product(*map(support,obj)):
            mix[o,blocks.index(coeff)]=1
    owner={}
    coef=np.zeros((size,Q),dtype=np.int64)
    bad=np.zeros_like(coef)
    for h,t,obj,sign in terms:
        o=store.index(obj)
        assert owner.setdefault((o,h),t)==t
        coef[o,h]+=sign
    for h,t,obj,sign in set(terms):
        bad[store.index(obj),h]+=sign
    for h,t in product(range(Q),range(m)):
        rows=[o for o in range(size) if owner.get((o,h))==t]
        assert np.array_equal(coef[rows,h]@mix[rows],np.eye(Q,dtype=np.int64)[h])
    paired=[]
    for j,h in product(range(Q),repeat=2):
        if j==h:
            continue
        F=C[j]-C[h]
        representatives=pts[(pts[:,sorted(F)]==0).all(axis=1)]
        z=ix(R[j],representatives)
        v=ix(C[h],representatives)
        paired.append((j,h,maps[F],z,v))
    rng=np.random.default_rng(49)
    failures=Counter()
    for mod in (2,4,64,4096):
        A=rng.integers(0,mod,size=(D,D))
        B=rng.integers(0,mod,size=(D,m))
        U=rng.integers(0,mod,size=(D,m))
        X=np.zeros((Q,len(pts)),dtype=np.int64)
        for h in range(Q):
            r,c=rowcol(h)
            X[h]=A[r+ix(R[h],pts),c+ix(C[h],pts)]
        a=mix@X
        y=np.zeros((size,Q,s),dtype=np.int64)
        u=np.zeros_like(y)
        for (o,h),t in owner.items():
            r,c=rowcol(h)
            y[o,h]=B[c:c+s,t]
            u[o,h]=coef[o,h]*U[r:r+s,t]
        spread=np.einsum('hvi,ohv->oi',M_R,y)
        responses=np.einsum('jzi,oi->ojz',M_C,a*spread)
        adj=spread*np.einsum('jzi,ojz->oi',M_C,u)
        for j,h,F,z,v in paired:
            x=(a@F.T)*y[:,h,v]
            for col in range(len(z)):
                responses[:,j,z[col]]-=x[:,col]
            adj-=(u[:,j,z]*y[:,h,v])@F
        def combine(weights):
            result=np.zeros((D,m),dtype=np.int64)
            for (o,h),t in owner.items():
                r,c=rowcol(h)
                result[r:r+s,t]+=weights[o,h]*responses[o,h]
            return result
        out=combine(coef)
        assert np.array_equal(out,A@B)
        failures[str(mod)]=int(np.count_nonzero((combine(bad)-A@B)%mod))
        transposed=mix.T@adj
        out2=np.zeros((D,D),dtype=np.int64)
        for h in range(Q):
            r,c=rowcol(h)
            out2[r+ix(R[h],pts),c+ix(C[h],pts)]=transposed[h]
        assert np.array_equal(out2,U@B.T)
    assert sum(failures.values())
    return dict(side=D,short_axis=m,arrays=size,active_destinations=len(owner),
                signed_references=len(terms),duplicate_signed=len(terms)-len(set(terms)),
                product_entries_checked=4*(D*m+D*D),wrong_entries_if_deduplicated=dict(failures))


if __name__=='__main__':
    assert __debug__
    fixtures=[layouts(*args) for args in ((11,2),(3,4),(2,6))]
    print(json.dumps(dict(constants=constants(),slices=[x[0] for x in fixtures],
                          coupled=circuit(fixtures[-1][1])),indent=2))
