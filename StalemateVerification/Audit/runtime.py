"""Compile the original Lean checking definitions without initializing unrelated proof modules.
The small comparison also runs the original imported CheckPrices module directly."""
from pathlib import Path
import sys
lean=Path(sys.argv[1])
def code(n):
    return (lean/(n+'.lean')).read_text()
def pick(s,start,end):
    return s[s.index(start):s.index(end)]+'\n'
p='''import CppSetup
import BlackMoves
namespace Chess.Cpp
open Ledger Kind Groups
'''
p+=pick(code('CppPrices'),'structure Surface','def Fixed')+pick(code('CppPrices'),'def toll','def RealEdge')
p+=pick(code('CppBank'),'abbrev Rate','theorem wipe')+pick(code('CppSlack'),'def wealth','/-- On a capture')
p+=pick(code('CppOfferEvent'),'abbrev OfferKey','def Crosses')+pick(code('CppFixed'),'def omitOne','theorem EndsAt.omit')
s=code('CppPriceCheck')
for a,b in [('def permit','theorem shape_permit'),('def edgeCheck','theorem kind_mem'),('def crossed','theorem crossed_sound'),('def interval','theorem in_interval'),('structure Bids','def fromAudit')]:
 p+=pick(s,a,b)
p+=pick(code('CppCheckedData'),'def wallCheck','variable {r : Config}')
p+='end Chess.Cpp\n'+code('CheckPrices').split('import CppSetup')[1]
Path(sys.argv[2]).write_text(p)
