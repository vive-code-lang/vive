"""Bounded experiment over the emitter's typed procedure text, not a Core optimizer."""
import re


def omit_terminal_word_drops(text, mapping):
    lines=text.splitlines(keepends=True)
    remove=set();words=set()
    for index,line in enumerate(lines):
        stripped=line.strip()
        if re.match(r'(private )?proc ',stripped):words=set()
        elif stripped.startswith('locals '):
            words={slot.rsplit(':',1)[0] for slot in stripped.split()[1:] if slot.endswith(':word')}
        elif stripped in ('return ok','return err'):
            before=index-1
            while before>=0:
                drop=re.fullmatch(r'\s*drop (\w+)\s*',lines[before])
                if drop is None:break
                if drop[1] in words:remove.add(before)
                before-=1
        elif stripped=='end':words=set()
    positions={};kept=[]
    for index,line in enumerate(lines):
        if index not in remove:
            kept.append(line);positions[index+1]=len(kept)
    result=[]
    for row in mapping:
        # The normal emitter's terminal scratch drops have no source position.
        # Refuse an unexpected mapped deletion instead of silently losing it.
        old=row['core_line'];assert old in positions
        new=positions[old];assert lines[old-1]==kept[new-1]
        result.append(dict(row,core_line=new))
    return ''.join(kept),result,len(remove)
