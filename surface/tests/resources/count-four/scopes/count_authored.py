"""Independent authored-Source lexical count; no language/compiler imports.

Words, integers, longest recognized compound operators and individual punctuation
are lexical units. Whitespace and // or /* */ comments are excluded. No EOF unit
is fabricated. Only the complete two authored Source files are counted.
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
explicit=count(root/'explicit-409.vive');compact=count(root/'program.vive')
report={'format':'independent-authored-source-lexical-count-1',
        'status':'source-only-measurement-not-a-language-or-runtime-check',
        'unit':'Identifier/keyword, integer, compound operator or individual punctuation; comments/whitespace omitted; no syntheticEOF.',
        'input_scope':'Complete authored Source text including all declarations, signatures, private helper when present and public body; no omitted authored setup.',
        'explicit':{k:v for k,v in explicit.items() if k!='units'},
        'compact':{k:v for k,v in compact.items() if k!='units'},
        'lexical_units_removed':explicit['authored_lexical_units']-compact['authored_lexical_units'],
        'bytes_removed':explicit['bytes']-compact['bytes'],
        'historical_count_note':'The earlier Parser length696 included its syntheticEOF. This independent unit counts695 authored lexemes for that same exact explicit Source; preserve historical measurements and their units.',
        'limits':'No loaded provider/context/tool/edit cost, model tokens, performance or whole-agent gain is measured.'}
(root/'COUNTS.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:{kk:vv for kk,vv in value.items() if kk!='units'} if isinstance(value,dict) else value
                  for k,value in report.items() if k in ('status','explicit','compact','lexical_units_removed','bytes_removed')}))
