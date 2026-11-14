"""Independent authored-Source lexical count; no language/compiler imports.

Words, integers, longest recognized compound operators and individual punctuation
are lexical units. Whitespace and // or /* */ comments are excluded. No EOF unit
is fabricated. Only the complete three authored Source files are counted.
"""
import json
from pathlib import Path

COMPOUND=(':=','->','=>','..','==','!=','<=','>=','&&','||','<<','>>')
PUNCTUATION=set('{}();,:.+*<>=!?/%&|^[]-')


def count(path):
    text=path.read_text();index=0;units=[]
    while index<len(text):
        c=text[index]
        if c.isspace():
            index+=1;continue
        if text.startswith('//',index):
            end=text.find('\n',index+2);index=len(text) if end<0 else end;continue
        if text.startswith('/*',index):
            end=text.find('*/',index+2)
            if end<0:raise ValueError('unterminated authored comment')
            index=end+2;continue
        start=index
        if c.isascii() and (c.isalpha() or c=='_'):
            index+=1
            while index<len(text) and text[index].isascii() and (text[index].isalnum() or text[index]=='_'):
                index+=1
            units.append(text[start:index]);continue
        if c.isascii() and c.isdigit():
            index+=1
            while index<len(text) and (text[index].isdigit() or text[index]=='_'):
                index+=1
            units.append(text[start:index]);continue
        operator=next((op for op in COMPOUND if text.startswith(op,index)),None)
        if operator is not None:
            units.append(operator);index+=len(operator);continue
        if c in PUNCTUATION:
            units.append(c);index+=1;continue
        raise ValueError(f'unsupported authored character at{index}: {c!r}')
    return {'source':path.name,'bytes':len(text.encode()),'lines':len(text.splitlines()),
            'authored_lexical_units':len(units),'units':units}


root=Path(__file__).resolve().parent
sources=[count(root/name) for name in ('explicit-409.vive','primary-410.vive','program.vive')]
report={'format':'informed-propagation-authored-lexical-count-1',
        'status':'independent-authored-source-counts-only',
        'unit':'Identifiers/keywords, integers, compound operators and punctuation; comments/whitespace omitted; no syntheticEOF.',
        'input_scope':'Complete authored client Sources including all declarations, signatures, private helper where present and public body.',
        'sources':[{k:v for k,v in row.items() if k!='units'} for row in sources],
        'lexical_units_removed_from_primary':sources[1]['authored_lexical_units']-sources[2]['authored_lexical_units'],
        'lexical_units_removed_from_explicit':sources[0]['authored_lexical_units']-sources[2]['authored_lexical_units'],
        'limits':'No compiler-derived counts, provider/context/tool/edit cost, model tokens, runtime or whole-agent gain measured.'}
(root/'COUNTS.json').write_text(json.dumps(report,indent=2)+'\n')
print((root/'COUNTS.json').read_text())
