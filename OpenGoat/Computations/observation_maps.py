"""Exact CBA observation certificates for OpenGoat 3c73b4fe69cc and 3fd2ce427846.

Run with Python 3.10+ without additional packages. The first calculation uses
A1, A2, A3, C0, C1, C2, C3 with A4 = C4 = 0. The second uses the differences
between consecutive entries, in chronological order within each colour.
An observation at offset 0 reads the step from time 4 to time 5.
"""
from fractions import Fraction
from itertools import combinations
def matrix_product(A,B):
 return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def eye(n):
 return [[int(i==j) for j in range(n)] for i in range(n)]
def reduce_rows(M):
 n=len(M)
 aug=[[Fraction(x) for x in r+s] for r,s in zip(M,eye(n))];det=1
 for i in range(n):
  piv=next((k for k in range(i,n) if aug[k][i]),None)
  if piv is None:return 0,None
  if piv!=i:aug[i],aug[piv]=aug[piv],aug[i];det=-det
  d=aug[i][i];det*=d
  aug[i]=[x/d for x in aug[i]]
  for j in range(n):
   if j!=i:
    c=aug[j][i]
    aug[j]=[x-c*y for x,y in zip(aug[j],aug[i])]
 assert all(r[:n]==s for r,s in zip(aug,eye(n)))
 return det,[r[n:] for r in aug]
def simulate(initial):
 A=[0]+initial[:3]+[0]; C=initial[3:]+[0]
 for n in range(7):
  C.append(A[n+4]+C[n+4]-A[n+1])
  A.append(A[n+3]+C[n]-C[n+5])
 B=[-a-c for a,c in zip(A,C)]
 return [[T[i+1]-T[i] for i in range(4,11)] for T in (A,B,C)]
def observe(k,basis):
 return list(map(list,zip(*(simulate(s)[k] for s in basis))))
def certify(M):
 d,I=reduce_rows(M)
 assert abs(d)==1 and all(x.denominator==1 for r in I for x in r)
 I=[list(map(int,r)) for r in I]
 assert matrix_product(I,M)==matrix_product(M,I)==eye(7)
 return int(d),I
def pretty(M):
 return ';'.join(','.join(map(str,row)) for row in M)

from math import gcd
def normalized(u):
 return [-sum(u[i:3]) for i in range(3)]+[-sum(u[i:]) for i in range(3,7)]
def paired():
 basis=list(map(normalized,eye(7)))
 a,c=observe(0,basis),observe(2,basis)
 groups={}
 inv=None
 for times in combinations(range(7),4):
  H=[r for i in times for r in (a[i],c[i])]
  dets=[int(reduce_rows(H[:i]+H[i+1:])[0]) for i in range(8)]
  key=''.join(map(str,times))
  groups.setdefault(gcd(*dets),[]).append(key)
  if key=='0123':
   d,I=certify(H[:7])
   inv=[r+[0] for r in I]
   assert matrix_product(inv,H)==eye(7)
 return groups,inv

if __name__ == "__main__":
    for k in range(3):
        M=observe(k,eye(7))
        d,I=certify(M)
        print("ABC"[k], "determinant",d,"rows",pretty(M),"integer inverse",pretty(I))
    groups,I=paired()
    assert len(groups[1])==30
    assert groups[0]==["0236","0345","1456"] and groups[2]==["0146","0256"]
    print("GCD of maximal minors",groups)
    print("Reconstruction for 0123",pretty(I))
