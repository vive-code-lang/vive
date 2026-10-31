"""Small deliberate edits to admitted Core, never production lowering."""
import re


def mutate(text, kind):
    rows=text.splitlines()
    call=next(i for i,row in enumerate(rows) if row.strip().startswith('call av1_sized_obu_header '))
    actual=rows[call].split()[2]
    good,bad=rows[call].split(' -> ')[1].split()
    start,refused=rows.index(good+':')+1,rows.index(bad+':')+1
    end=next(i for i in range(refused,len(rows)) if rows[i].strip().startswith('jump '))
    snapshots=[i for i in range(start,refused-1) if re.fullmatch(r'  set v\d+ v\d+',rows[i])][:3]
    assert len(snapshots)==3
    fields=[rows[i].split()[1] for i in snapshots]
    tagline=next(i for i in range(snapshots[-1]+1,refused-1) if re.fullmatch(r'  set v\d+ 1',rows[i]))
    tag=rows[tagline].split()[1]
    if kind=='span-and-payload-swapped':
        a,b=snapshots[:2];left,right=rows[a].split(),rows[b].split()
        rows[a]='  set '+left[1]+' '+right[2]
        rows[b]='  set '+right[1]+' '+left[2]
    elif kind=='refusal-tagged-as-success':
        i=next(i for i in range(refused,end) if rows[i]=='  set '+tag+' 0')
        rows[i]='  set '+tag+' 1'
    elif kind=='ignored-selected-field-guard-removed':
        i=next(i for i in range(start,refused) if rows[i].startswith('  le '+fields[2]+' 15 else '))
        rows.pop(i)
    else:
        match=re.fullmatch(r'(v\d+)\[(v\d+),(v\d+)\]',actual)
        assert match
        root,first,length=match.groups()
        if kind=='whole-parent-instead-of-window':
            rows[call]=rows[call].replace(' '+actual+' ',' '+root+' ',1)
        elif kind=='missing-inverted-bound':
            i=next(i for i in range(call) if re.fullmatch(r'  le '+first+r' v\d+ else \w+',rows[i]))
            rows.pop(i)
        else:
            assert kind=='payload-containment-added'
            guard=next(row for row in rows[start:refused] if row.startswith('  le '+fields[2]+' 15 else '))
            trap=guard.split()[-1]
            rows.insert(tagline,'  le '+fields[0]+' '+length+' else '+trap)
    result='\n'.join(rows)+'\n'
    assert result!=text
    return result
