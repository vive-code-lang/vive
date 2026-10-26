"""Research only: expand private-word projection and single-field adapter templates to ordinary Core."""
import re

def slots(tokens):
    if tokens == '-':return {}
    return {n.rstrip('?'):(t,n.endswith('?')) for token in tokens.split() for n,t in [token.split(':',1)]}

def foreign_decls(src):
    leaf={}
    for line in src.splitlines():
        match=re.fullmatch(r'private foreign trusted nounwind proc (\w+) c \w+ in (.+) ok (.+) err (.+)',line)
        if not match: continue
        name,entry,yes,no=match.groups(); args=slots(entry)
        def exit_slots(expr):
            if expr=='-':return []
            terms=expr.split()
            return [n for n,(_,vacant) in args.items() if not vacant]+terms[1:] if terms[0]=='=' else terms
        leaf[name]=(args,exit_slots(yes),exit_slots(no))
    return leaf

def fresh(base,used):
    value=base
    while value in used:value+='_'
    used.add(value);return value

def lower(src):
    resources={line.split()[1]:slots(' '.join(line.split()[2:])) for line in src.splitlines() if line.startswith('resource ')}
    foreign=foreign_decls(src)
    def bind(match):
        op,name,slot,marker,ty,leaf=match.groups(); args,yes,no=foreign[leaf]
        if len(resources[ty])!=1 or next(iter(resources[ty].values()))!=('word',False) or len(args)!=1:
            raise ValueError('template needs one word field and one foreign word operand')
        formal,(typ,vacant)=next(iter(args.items())); acquiring=op=='acquire'
        if typ!='word' or vacant!=acquiring or bool(marker)!=acquiring or no or yes!=([formal] if acquiring else []):
            raise ValueError('foreign ownership outcomes do not fit the selected template')
        h=fresh('h',{slot})
        if acquiring:
            return f'proc {name} in {slot}?:{ty} ok {slot} err -\n  locals {h}:word\n  call {leaf} {h} ?\n  pack {slot} {h}\n  return ok\nend'
        return f'proc {name} in {slot}:{ty} ok - err -\n  locals {h}:word\n  unpack {slot} {h}\n  call {leaf} {h} ?\n  return ok\nend'
    src=re.sub(r'^(acquire|consume) (\w+) (\w+)(\??):(\w+) via (\w+)$',bind,src,flags=re.M)
    def fields(match):
        lines=match[0].splitlines()
        if not any(line.strip().startswith('field.word ') for line in lines):return match[0]
        types=slots(lines[0].split(' in ',1)[1].split(' ok ',1)[0])
        locals_line=next((i for i,line in enumerate(lines) if line.strip().startswith('locals ')),None)
        if locals_line is None:lines.insert(1,'  locals');locals_line=1
        else: types.update(slots(lines[locals_line].strip()[7:]))
        used=set(types); extra=[]; result=[]
        for line in lines:
            if not line.strip().startswith('field.word '): result.append(line);continue
            _,dst,owner,field=line.split()
            parent=fresh('root_ref',used);child=fresh('field_ref',used)
            extra.extend([parent+':ref<'+types[owner][0]+'>',child+':ref<word>'])
            result += [f'  ref.local {parent} {owner}',f'  ref.field {child} {parent} {field}',
                       f'  ref.word {dst} {child}',f'  drop {child}',f'  drop {parent}']
        result[locals_line]+=' '+' '.join(extra)
        return '\n'.join(result)
    return re.sub(r'^(?:private )?proc \S+ .*?^end$',fields,src,flags=re.M|re.S)
