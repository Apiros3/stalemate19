"""Emit one proposition for each node and join results with ordinary Lean proofs."""
from pathlib import Path
import subprocess
def emit(src,n,i,out,text,nodes):
    path=out/f'P{n}R{i}.txt'
    path.write_text(text)
    raw=subprocess.check_output(['lean','-DwarningAsError=true','--run',str(Path(__file__).with_name('Trace.lean')),str(path)],text=True)
    it=iter(raw.splitlines())
    decls=["def cfg := fromInput row (proposal row)"]
    proof=[]
    def move(a,b,t):
        k=['rook','knight','bishop','queen','king','pawn'][t]
        return f"⟨({a%8},{a//8}),({b%8},{b//8}),.{k}⟩"
    def tree(name,expr,d):
        cost,*moves=map(int,next(it).split())
        assert len(moves)%3==0 and cost in (0,1)
        ms=[move(*moves[j:j+3]) for j in range(0,len(moves),3)]
        decls.append(f"def n{name} : Node := {expr}")
        decls.append(f"theorem shape{name} : Fused.frontier cfg {d} n{name} = some ({cost},[{','.join(ms)}]) := by decide +kernel")
        children=[]
        for j,m in enumerate(ms):
            ch=name+'_'+str(j)
            count=tree(ch,f"child cfg n{name} {m}",d-1)
            children.append((ch,count))
        total=sum(v for _,v in children)
        proof.append(f"theorem ans{name} : Fused.solve cfg {d} n{name} = ⟨false,{cost+total}⟩ := by")
        proof.append(f"  apply Fused.step (c:={total}) shape{name}")
        remaining=total
        for ch,count in children:
            remaining-=count
            proof.append(f"  refine Fused.plus (h:={count}) (c:={remaining}) ?_ ?_")
            proof.append(f"  · exact ans{ch}")
        proof.append("  exact Fused.empty _")
        return cost+total
    if n==17:
        a=tree('a','root cfg black 8 9 0',17)
        b=tree('b','root cfg white 8 8 0',16)
        assert a+b==nodes
        term=f"Fused.result17 (pot:=proposal) (row:=row) (c:={a}) (k:={b}) (by decide +kernel) ansa ansb"
    else:
        a=tree('a','root cfg white 9 9 0',18)
        assert a==nodes
        term=f"Fused.result18 (pot:=proposal) (row:=row) (c:={a}) (by decide +kernel) ansa"
    assert not list(it)
    proof.append(f"theorem rejected : evaluate proposal row {n} = ⟨false,{nodes}⟩ := {term}")
    head=src[:src.index("theorem rejected")].replace('import CppSetup','import NodeProof')
    tail=src[src.index("#print axioms"):]
    return head+'\n'.join(decls+proof)+'\n'+tail
