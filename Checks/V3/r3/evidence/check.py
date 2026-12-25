"""Pruned cyclic scans and signed adjoint on toy sizes, exact ceiling and page checks.
No full-scale circuits, packet erasure codes or performance measurements.
"""
from itertools import combinations, product
from collections import defaultdict
from math import comb
from random import Random
import json, sys

def replace(x,i,v):
    return x[:i]+(v,)+x[i+1:]

def trace(p,g,neg,pos,k,sets):
    """One copy per coefficient using first surviving start. No packet mixing."""
    E=range(g)
    X=list(product(range(p),repeat=g))
    inp={x:i for i,x in enumerate(X)}
    output={}
    counts=defaultdict(int)
    wires=[None]*len(X)
    def gate(terms):
        wires.append(tuple(terms))
        return len(wires)-1
    for start in E:
        old={x:(i,0) for x,i in inp.items()}
        for step in E:
            i=(start+step)%g
            new={}
            for x,(parent,score) in old.items():
                if x[i]!=0:
                    if score>=neg: new[x]=(parent,score-neg)
                else:
                    # The input row at zero is used here, just not copied to a point output.
                    ids=[old[replace(x,i,z)] for z in range(p)]
                    assert all(b==score for a,b in ids)
                    new[x]=(gate((a,1) for a,b in ids),score+pos)
            old=new
        for z,(node,score) in old.items():
            if z.count(0)>=k:
                output.setdefault(z,node)
                counts[z]+=1
                assert score==z.count(0)*(pos+neg)-g*neg
    assert len(output)==sum(comb(g,i)*(p-1)**(g-i) for i in range(k,g+1))
    assert min(counts.values())*pos>=k*(pos+neg)-neg*g>0
    ports=[]
    for F in sets:
        assert len(F)>=k
        d={z:node for z,node in output.items() if all(z[i]==0 for i in F)}
        assert len(d)==p**(g-len(F))
        raw=d.copy()
        for i in E:
            if i not in F:
                d={x:(node if x[i] else gate([(node,1)]+[(d[replace(x,i,j)],-1)
                      for j in range(1,p)])) for x,node in d.items()}
        ports.append((F,d,raw))
    rng=Random(555)
    bad={x:0 for x in ('noInverse','lostFanout','wrongDifference')}
    for mod in (2,4,97,65536):
        a=[rng.randrange(mod) for _ in X]
        v=a.copy()
        for ins in wires[len(X):]:
            v.append(sum(v[node]*sign for node,sign in ins)%mod)
        back=[0]*len(wires)
        overwrite=back.copy()
        want=[0]*len(X)
        def mask(x,F):
            return tuple(0 if i in F else z for i,z in enumerate(x))
        recovered={}
        for F,d,raw in ports:
            marginal=dict.fromkeys(d,0)
            y={x:rng.randrange(mod) for x in d}
            for x,i in inp.items():
                r=mask(x,F)
                marginal[r]=(marginal[r]+a[i])%mod
                want[i]=(want[i]+y[r])%mod
            for x,node in d.items():
                assert v[node]==marginal[x]
                bad['noInverse']+=int(v[raw[x]]!=marginal[x])
                back[node]=(back[node]+y[x])%mod
                overwrite[node]=y[x]
            recovered[F]={x:v[node] for x,node in d.items()}
        for b in (back,overwrite):
            for node in range(len(wires)-1,len(X)-1,-1):
                for i,s in wires[node]: b[i]=(b[i]+b[node]*s)%mod
        assert back[:len(X)]==want
        bad['lostFanout']+=sum(x!=y for x,y in zip(overwrite,want))
        # Compare both directional differences on a true overlapping assignment.
        J,H=sets[:2]
        U=frozenset(E)
        vec={mask(x,U-H):rng.randrange(mod) for x in X}
        truth=defaultdict(int)
        for x,i in inp.items(): truth[mask(x,J)]+=a[i]*vec[mask(x,U-H)]
        for F in (J-H,H-J):
            got=defaultdict(int)
            for x,d in recovered[F].items():
                got[mask(x,J)]+=d*vec[mask(x,U-H)]
            wrong=sum((got[x]-truth[x])%mod!=0 for x in truth)
            if F==J-H: assert wrong==0
            else: bad['wrongDifference']+=wrong
    assert all(bad.values())
    return dict(p=p,g=g,q=k,coefficients=len(output),arrays=len(ports),ports=sum(len(d) for _,d,r in ports),
                input=len(X),nodes=len(wires),goodStartsMin=min(counts.values()),mismatchesWhenBroken=bad)

def test(p,g,neg,pos,k):
    U=frozenset(range(g))
    J=frozenset(range(g//2))
    H=frozenset(range(k,k+g//2))
    Fs=[J,H,J-H,H-J,U-J,U-H,J,H,U]
    return trace(p,g,neg,pos,k,Fs)

def scale():
    c=65512
    j=2048
    A=2**65536*11**212480
    assert A<2**800717 and 2**c<A
    assert 10**10>9**9*11
    def dims(w):
        L=max(1,(w+c-1)//c)
        b=(L+j-1)//j
        assert w<=c*L<=c+w and L<=j*b<L+j
        assert 2000*c*b<=w+2000*c
        assert (4*800717+7220)*L==49*c*L
        return (w,L,b)
    z=sorted({0,1,2}|{l*c+i for l in (1,2,3,j-1,j,j+1,j*j) for i in (-1,0,1)})
    assert all((m+1).bit_length()==13 for m in (638*7,638*8))
    assert 2*((49*13+1)//2)==638
    assert 2**637 > 2**319+1 and 3*0+1==1 and 3*1+1==4
    return dict(baseBits=A.bit_length(),cases=[dims(w) for w in z],
                fullPage=[638,[4466,5104],13,319,638])

def pressure():
    from pathlib import Path
    from importlib.util import module_from_spec, spec_from_file_location
    spec=spec_from_file_location("waves", Path(__file__).resolve().parents[2]/"externalcheck/online_pressure.py")
    waves=module_from_spec(spec)
    spec.loader.exec_module(waves)
    z=[]
    for w in range(32,257):
        p=(49*w+1)//2
        T=(2**w-2-3*p*p-10*p-7)//(p+2)
        k=T+2*p+3
        n=(k+2*p)+(k+2*p+1)+p*(k+p-1)
        assert T>0 and (n+1).bit_length()==w and n==3*p*p+10*p+7+(p+2)*T
        if w in (32,33,48,64):
            result=waves.replay(p)
            assert result['all_prices_verified']
            z.append((w,p,k,T,n,waves.ratio(w*T,k),result["wave_count"],result['request_count']))
    return {'columns':'w p k T N wT/k waves requests','results':z}

if __name__=='__main__':
    if '--pressure' in sys.argv:
        print(json.dumps(pressure(),indent=2))
    else:
        print(json.dumps(dict(circuit=[test(11,4,10,99,1),test(4,6,2,5,2),test(3,8,2,3,4)],
              scaling=scale()),indent=2))
