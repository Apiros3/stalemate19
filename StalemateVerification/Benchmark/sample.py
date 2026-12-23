from cases import *
import random,sys
rows=list(records())
def pick(arr,k):return sorted(arr,key=lambda r:abs(r[2]-k))[0]
s=[(19,1,656193,(cpp/'loyd.txt').read_text().strip())]
for n in (17,18):
 for ct in [50,2000,10000,100000,500000,1000000,1600000,3900000]:
  s.append(pick([r for r in rows if r[0]==n],ct))
 s.append(max((r for r in rows if r[0]==n),key=lambda r:r[2]))
s.sort(key=lambda r:r[2])
for n,i,c,r in s:print(n,i,r)
