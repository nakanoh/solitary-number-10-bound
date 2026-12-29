"""Proof tree verifier. Python 3.10+, integers only. No factoring/oracle at replay."""
import json
from collections import Counter
from math import prod, gcd, isqrt
from pathlib import Path

TARGET = ('friend10',80,0)
B = 10 ** TARGET[1]
FR = TARGET[0] == "friend10"

def need(b):
    if not b:
        raise ValueError("invalid proof")

def small_primes(lo, hi):
    return [p for p in range(lo,hi) if all(p%d for d in range(2,isqrt(p)+1))]

def verify(cert):
    need(set(cert)=={'task','power','cutoff','primes','summary','trace'})
    need((cert['task'], cert['power'], cert['cutoff'])==TARGET)
    P={2}
    for p,a,qs in cert['primes']:
        need(type(p)==type(a)==int and p>max(P) and 1<a<p)
        need(qs==sorted(qs) and all(type(q)==int and q in P for q in qs))
        need(prod(qs)==p-1 and pow(a,p-1,p)==1)
        need(all(pow(a,(p-1)//q,p)!=1 for q in set(qs)))
        P.add(p)
    trace=iter(cert['trace'])
    counts=Counter()
    depth=0
    def remove(r,p):
        need(type(p)==int and p>2 and p in P and r%p==0)
        e=0
        while r%p==0:
            e+=1
            r//=p
        return e,r

    def branch(d,a,b,c,level,i,p,e,other):
        bound=(2*B//b if i else B//d)//other
        v=p**e
        while v<=bound:
            if e%2==0 or (i==1 and c%2==1 and p%4==1 and e%4==1):
                w=(p*v-1)//(p-1)
                if i:
                    node(d,a,b*v,c*w,level+1)
                else:
                    node(d*v,a*w,b,c,level+1)
            e+=1
            v*=p

    def node(d,a,b,c,level):
        nonlocal depth
        depth=max(level,depth)
        row=next(trace)
        need(type(row)==list)
        op,*arg=row
        counts[op]+=1
        m,n=(5*a//gcd(5*a,9*d),1) if FR else (c//gcd(c,2*d),a//gcd(a,b))
        if op=='basic':
            need(not arg and (gcd(m,d)>1 or gcd(n,b)>1 or d*m>B or b*n>2*B))
        elif op=='three':
            need(not arg and FR and m%3==0)
        elif op=='excess':
            need(not arg and (5*a>9*d if FR else a*c>2*d*b))
        elif op in ('lift0','lift1'):
            i=int(op[-1])
            r=(m,n)[i]
            need(arg and sorted(set(arg))==arg)
            need(all(remove(r,p)[0]%2==1 for p in arg))
            skip=max([1]+[p for p in arg if i and c%2 and p%4==1])
            need((d,b)[i]*r*prod(arg)>(i+1)*B*skip)
        elif op=='split':
            i,p=arg
            need(type(i)==int and i in (0,1) and (d,b)[i]%p!=0)
            e,other=remove((m,n)[i],p)
            branch(d,a,b,c,level,i,p,e,other)
        else:
            raise ValueError(op)
    if FR:
        need(5*18==9*10 and 5*13*781>9*9*625 and 5*121*31>9*81*25)
        need(5*13*31*183>9*9*25*169)
        node(1,1,1,1,0)
    else:
        cap=TARGET[2]
        factor=x=y=1
        for p in small_primes(cap,500):
            if factor*p>2*B:
                break
            x*=p
            y*=p-1
            factor*=p*p
        else:
            raise ValueError("insufficient support scan")
        need(x*x<2*y*y)
        for p in small_primes(3,cap):
            for i in (0,1):
                branch(1,1,1,1,0,i,p,1,1)
    need(next(trace,False) is False and sum(counts.values())==len(cert['trace']))
    check=dict(events=dict(counts),max_depth=depth,prime_count=len(P)-1)
    need(check==cert['summary'])
    return check

if __name__=='__main__':
    print("PASS",TARGET,verify(json.loads(Path(__file__).with_name('certificate.json').read_text())))
