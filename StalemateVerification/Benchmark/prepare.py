"""Rebuild the C++ control inputs and check the bundled versions."""
from cases import *
import subprocess as sp
import sys
rows={(n,i):row for n,i,c,row in records()}
rows[19,1]=(cpp/'loyd.txt').read_text().strip()
if not (here/'timed').is_file():
 sp.run(['g++','-std=c++20','-O3','-msse4.2','-I',cpp/'src',here/'timed.cpp','-o',here/'timed'],check=True)
def regen(pairs):
 data=''.join(f"{n} {i} {rows[n,i]}\n" for n,i in pairs)
 return sp.check_output([here/'timed','export'],input=data,text=True)
s=sp.check_output([sys.executable,here/'sample.py'],text=True)
assert s==(here/'expensive').read_text()
x=sp.check_output([here/'timed','export'],input=s,text=True)
assert x==(here/'expensive.txt').read_text()
assert regen([(18,50754),(18,24380)])==(here/'restarts.txt').read_text()
cached=regen([(18,103422),(18,43427)])
assert ''.join(l for l in cached.splitlines(keepends=True) if l.split()[2]=='1')==(here/'cachemore.txt').read_text()
assert regen([(18,40142)])==(here/'second.txt').read_text()
print('The C++ row data, prices, outcomes and node counts agree for all targeted controls.')
