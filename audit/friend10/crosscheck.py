"""Second implementation. Stack of prime-exponent assignments, no shared modules."""
from pathlib import Path
import json
from fractions import Fraction as Q
from math import prod,lcm
task,k,cut=('friend10',80,0)
cap=10**k
sides=1 if not cut else 2
cert=json.loads(Path(__file__).with_name("certificate.json").read_text())
def check(test):
    if not test: raise ArithmeticError("cross-check failed")
def modpow(x,n,m):
    y=1
    for bit in bin(n)[2:]:
        y=(y*y)%m
        if bit=='1':y=y*x%m
    return y
proved={2}
for p,a,qs in cert['primes']:
    check(p not in proved and set(qs)<=proved and prod(qs)+1==p)
    check(modpow(a,p-1,p)==1 and 1<a<p)
    for q in set(qs):
        check(modpow(a,(p-1)//q,p)!=1)
    proved.add(p)
def expand(path,i,p,req):
    check(all(j!=i or q!=p for j,q,e in path))
    other=prod(q**e for j,q,e in path if i==j)
    available=(i+1)*cap
    for e in range(1,available.bit_length()+1):
        power=p**e
        if power*other>available:break
        if lcm(req,power)>available//other:continue
        if req%p**(e+1)==0:continue
        if (e%2 and not i) or (i and e%2 and (any(j and h%2 for j,q,h in path)
                              or sum(p**j for j in range(e+1))%4!=2)):
            continue
        yield path+[(i,p,e)]
stack=[]
if sides==2:
    primes=[n for n in range(3,201) if all(n%v for v in range(2,n))]
    ratios=[]
    for j in range(2):
        L=Q(1); qsq=1
        for q in primes:
            if q<cut:continue
            qsq*=q*q
            if qsq>(1+j)*cap*(q if j else 1):break
            L*=Q(q,q-1)
        else:raise ValueError("prime range")
        ratios.append(L)
    check(prod(ratios)<2)
    print('support upper bound',prod(ratios))
    for p in primes:
        if p<cut:
            for j in (0,1):stack.extend(expand([],j,p,1))
else:
    stack=[[]]
    for x in (3**4*5**2,3**2*5**4,3**2*5**2*13**2):
        check(5*sum(i for i in range(1,x+1) if x%i==0)>9*x)
stack.reverse()
leaves=0
for row in cert["trace"]:
    path=stack.pop()
    D=[prod(p**e for j,p,e in path if j==i) for i in (0,1)]
    sig=[prod(sum(p**t for t in range(e+1)) for j,p,e in path if j==i) for i in (0,1)]
    if sides==2: f=[Q(sig[1],2*D[0]),Q(sig[0],D[1])]
    else:f=[Q(5*sig[0],9*D[0])]
    R=[t.numerator for t in f]
    op,*args=row
    if op=='split':
        i,p=args
        check(p in proved and R[i]%p==0)
        stack.extend(reversed(list(expand(path,i,p,R[i]))))
        continue
    leaves+=1
    if op=='excess':check(prod(f)>1)
    elif op=='basic':
        check(any(R[i]*D[i]>(i+1)*cap or any(j==i and R[i]%p==0 for j,p,e in path)
                  for i in range(sides)))
    elif op=='three':check(sides==1 and R[0]%3==0)
    else:
        check(op in ['lift0','lift1'])
        i=int(op[-1])
        r=R[i]
        vals=[]
        for p in args:
            check(p in proved)
            e=0
            while r%p==0:e+=1;r//=p
            vals.append((p,e))
        for free in [None]+[p for p,e in vals if i and p%4==1 and not any(j and h%2 for j,q,h in path)]:
            least=prod(p**(e+(e%2 if p!=free else 0)) for p,e in vals)
            check(r*least*D[i]>(1+i)*cap)
check(not stack)
print("PASS independent reconstruction",task,len(cert['trace']),"events,",leaves,"terminal rows")
