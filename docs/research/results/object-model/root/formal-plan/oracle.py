"""Enumerate closed subsets independently of Core's pruning implementation."""
import json
from pathlib import Path


def greatest(nodes, candidates, needs):
    result = 0
    for subset in range(1 << nodes):
        if subset & ~candidates:
            continue
        if all(not (subset & (1 << i)) or not (needs[i] & ~subset) for i in range(nodes)):
            result |= subset
    return result


def main():
    literal = [
        ('empty',3,0,[0,0,0],0),
        ('self-cycle',1,1,[1],1),
        ('mutual-cycle',2,3,[2,1],3),
        ('unknown',1,1,[2],0),
        ('transitive-unknown',2,3,[2,4],0),
        ('independent-cycle',3,7,[2,1,8],3),
        ('missing-candidate',2,1,[2,0],0),
        ('all-connected',3,7,[7,7,7],7),
        ('unrelated-candidates',3,5,[0,0,0],5),
        ('longest-refusal-chain',3,7,[2,4,8],0),
    ]
    cases = []
    for name,nodes,candidates,needs,expected in literal:
        assert greatest(nodes,candidates,needs) == expected
        cases.append(dict(name=name,nodes=nodes,candidates=candidates,needs=needs,expected=expected))
    for nodes in range(1,4):
        row_bits = nodes+1
        for matrix in range(1 << (nodes*row_bits)):
            needs = [(matrix >> (i*row_bits)) & ((1 << row_bits)-1) for i in range(nodes)]
            for candidates in range(1 << nodes):
                cases.append(dict(name=f'exhaustive-{nodes}-{matrix}-{candidates}',nodes=nodes,
                    candidates=candidates,needs=needs,expected=greatest(nodes,candidates,needs)))
    path=Path(__file__).with_name('cases.json')
    with path.open('x') as out:
        json.dump(cases,out,separators=(',',':'));out.write('\n')
    print(len(cases),'frozen finite abstract cases; not source/native semantics')


if __name__=='__main__':main()
