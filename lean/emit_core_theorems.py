"""Combine the six longest-cycle cases for each of the 14 cores.
The imported certificates are the individually compiled and audited modules.
"""
import gzip,json
from pathlib import Path

def main():
    with gzip.open('../certificates26.json.gz','rt') as f:records=json.load(f)
    out=Path('Generated')/'CoreTheorems.lean'
    lines=[f'import Generated.Case_{i}_{c}' for i in range(1,15) for c in range(8,14)]
    lines+=['open Erdos580 Erdos580.GraphConnection','set_option maxHeartbeats 0','set_option warningAsError true']
    for i in range(1,15):
        rs=[r for r in records if r['i']==i]
        assert len(rs)==6 and len({r['m'] for r in rs})==1
        m=rs[0]['m']
        base=f'Case_{i}_8.coreEdges'
        lines+=[f'theorem core_{i}_of_long_cycle (G : SimpleGraph (Fin 13))',
                f'    (hm : {m} ≤ edgeCount G)',
                '    (hcycle : ∃ c : Nat, 8 ≤ c ∧ CycleAt G c) :',
                f'    Contains G (pattern 9 {base}) := by',
                '  classical','  by_contra habs','  obtain ⟨c,hc,hC⟩ := hcycle',
                '  have hbound := cycle_size_le G c hC']
        indent='  '
        for j in range(13,7,-1):
            lines+=[indent+f'by_cases h{j} : CycleAt G {j}',indent+'·',
                    indent+f'  apply Case_{i}_{j}.no_unlabeled_graph G hm h{j}',
                    indent+'  refine ⟨?_,?_⟩',
                    indent+f'  · change ¬ Contains G (pattern 9 {base})',
                    indent+'    exact habs',
                    indent+'  · intro p hp hthree h',
                    indent+'    have hb := cycle_size_le G p h',
                    indent+'    change CycleAt G p at h',
                    indent+'    interval_cases p']
            if j<13:
                for k in range(j+1,14):
                    lines+=[indent+f'    · exact h{k} h']
            indent+='  '
            lines+=[indent[:-2]+'·']
        lines+=[indent+'interval_cases c']
        for j in range(8,14):
            lines+=[indent+f'· exact h{j} hC']
        lines+=[f'#print axioms core_{i}_of_long_cycle','']
    out.write_text('\n'.join(lines)+'\n')
if __name__=='__main__':main()
