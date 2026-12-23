import sys,subprocess,bisect,collections
nm=subprocess.check_output(['nm','-n',sys.argv[1]],text=True)
symbols=[(int(z[0],16),z[2]) for l in nm.splitlines() if len(z:=l.split())==3 and z[1] in ['t','T','W','w']]
addresses=[a for a,s in symbols]
hist=collections.Counter()
for l in open(sys.argv[2]):
 s=l.strip()
 if s.startswith('0x'):s=symbols[bisect.bisect_right(addresses,int(s,16))-1][1]
 hist[s]+=1
print('samples',hist.total())
for n,k in hist.most_common(70):print(f'{100*k/hist.total():5.1f}',k,n)
