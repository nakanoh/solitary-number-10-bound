"""Negative tests against the arithmetic checker without hashes."""
import json
from pathlib import Path
from verify import verify
C=json.loads(Path(__file__).with_name('certificate.json').read_text())
verify(C)
n=0
def change(container,k,bad):
    global n
    old=container[k]
    container[k]=bad
    try:
        verify(C)
    except (StopIteration,ValueError,ArithmeticError,TypeError,IndexError,KeyError):
        n+=1
    else:
        raise RuntimeError('tamper accepted')
    finally:
        container[k]=old
change(C,'power',C['power']+1)
change(C,'cutoff',C['cutoff']+1)
change(C,'task','bogus')
change(C,'trace',C['trace'][:-1])
change(C,'trace',C['trace']+[['basic']])
change(C['summary'],'max_depth',0)
for i in [0,len(C['primes'])//2,-1]:
    line=C['primes'][i]
    change(line,1,1)
    change(line,2,line[2]+[2])
    change(line,0,line[0]*3)
for tag in C['summary']['events']:
    ix=[i for i,a in enumerate(C['trace']) if a[0]==tag]
    for i in dict.fromkeys([ix[0],ix[len(ix)//2],ix[-1]]):
        change(C['trace'],i,['bogus'])
        if tag=='split' or tag.startswith('lift'):
            change(C['trace'][i],-1,9)
print('PASS tamper',n)
