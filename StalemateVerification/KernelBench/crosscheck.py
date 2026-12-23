"""Compare certificate data directly against the archive and fresh C++ exports."""
import argparse,ast,gzip,re,subprocess,tempfile
from pathlib import Path
here=Path(__file__).resolve().parent

def checked(source,record,export):
    raw=source.read_text()
    row=ast.literal_eval(re.search(r'def row : Array Int := #(.*)',raw)[1])
    assert row==list(map(int,record.split()))==export[1:24]
    base=int(re.search(r': Potential :=\s*⟨(-?\d+),',raw)[1])
    assert base==export[24]
    literal=re.search(r'def table : Array Nat := #(.*)',raw)
    if literal:
        prices=ast.literal_eval(literal[1])
        assert 'table[pieceIndex k*64+index s]?.getD 0' in raw
    else:
        prices=[]
        for k in ['rook','knight','bishop','queen','king','pawn']:
            digits=int(re.search(r'\| \.'+k+r' => (0x[0-9a-f]+)',raw)[1],16)
            assert digits<2**512
            prices.extend((digits>>(8*i))&255 for i in range(64))
        assert '(digits k >>> (8 * index s)) % 256' in raw
    assert prices==export[25:409]
    assert export[409]==0
    number=re.search(r'evaluate proposal row \d+ = ⟨false,(\d+)⟩',raw)
    if number:assert int(number[1])==export[410]
    return export[410]

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,default=here.parent)
    p=parser.parse_args().root
    manifest=here/'certificates/Samples.lean'
    rows={n:{} for n in (17,18)}
    for name in re.findall(r'^import (P\d+R\d+)$',manifest.read_text(),re.M):
        n,i=map(int,name[1:].split('R'))
        assert i not in rows[n]
        rows[n][i]=manifest.with_name(name+'.lean')
    for path in (here/'larger').glob('P*.lean'):
        n,i=map(int,path.stem[1:].split('R'))
        assert i not in rows[n]
        rows[n][i]=path
    with tempfile.TemporaryDirectory(dir=here) as t:
        exe=Path(t)/'exportRows'
        subprocess.run(['g++','-std=c++20','-O3','-msse4.2','-I',p/'Cpp/src',p/'Audit/export.cpp','-o',exe],check=True)
        for n in (17,18):
            records={}
            with gzip.open(p/f'Cpp/cases{n}.txt.gz','rt') as f:
                for i,row in enumerate(f,1):
                    if i in rows[n]:records[i]=row
            assert set(records)==set(rows[n])
            inputs=''.join(f'{n} {row}' for row in records.values())
            raw=subprocess.check_output([exe],input=inputs,text=True)
            values=[]
            for (i,row),line in zip(records.items(),raw.splitlines(),strict=True):
                export=list(map(int,line.split()))
                assert len(export)==411 and export[0]==n
                values.append(checked(rows[n][i],row,export))
            assert sorted(values)==[0,1,2,3,5,10,20,50]
            print(f'{n} plies. Matched {len(values)} rows, {384*len(values)} entries and {sum(values)} C++ nodes.')
if __name__=='__main__':main()
