"""Research expander for statically named unary adapter forms. Produces ordinary Core."""
from dataclasses import dataclass
from pathlib import Path
import re
from string import Template


@dataclass
class Form:
    vacant: bool
    fields: tuple
    callee: tuple
    body: str


def shape(parameters, yes, no):
    parts = parameters.split()
    names = [token.split(':')[0].rstrip('?') for token in parts]
    types = [token.split(':')[1] for token in parts]
    vacant = [token.split(':')[0].endswith('?') for token in parts]

    def exits(spelling):
        items = spelling.split()
        if items == ['-']:
            return []
        if items[0] == '=':
            items = [n for n, v in zip(names, vacant) if not v] + items[1:]
        return [names.index(n) for n in items]

    return types, vacant, exits(yes), exits(no)


def contracts(text):
    result = {}
    for block in text.strip().split('endform'):
        if not block.strip():
            continue
        header, fields, via, *body = block.strip().splitlines()
        _, name, occupancy = header.split()
        args, ok, err = re.fullmatch(r'via (.+) ok (.+) err (.+)', via).groups()
        result[name] = Form(occupancy == 'vacant', tuple(fields.split()[1:]), shape(args, ok, err), '\n'.join(body))
    return result


def expand(source, forms):
    resources = {}
    for match in re.finditer(r'^resource (\w+) (.+)$', source, re.M):
        resources[match[1]] = tuple(slot.split(':')[1] for slot in match[2].split() if slot != 'read')
    foreign = {}
    for m in re.finditer(r'^private foreign trusted nounwind proc (\w+) c \w+ in (.+) ok (.+) err (.+)$', source, re.M):
        foreign[m[1]] = shape(*m.groups()[1:])

    def instantiate(m):
        kind, name, slot, vacant, ty, leaf = m.groups()
        form = forms[kind]
        if resources.get(ty) != form.fields:
            raise ValueError('resource must have the declared field types in this module')
        if bool(vacant) != form.vacant or foreign.get(leaf) != form.callee:
            raise ValueError('private local nounwind leaf and both return shapes must match')
        tmp = 'h' if slot != 'h' else 'h_'
        return Template(form.body).substitute(NAME=name, SLOT=slot, TYPE=ty, LEAF=leaf, TMP=tmp)

    kinds = '|'.join(map(re.escape, forms))
    return re.sub(r'^(' + kinds + r') (\w+) (\w+)(\??):(\w+) via (\w+)$', instantiate, source, flags=re.M)


if __name__ == '__main__':
    import sys
    print(expand(Path(sys.argv[1]).read_text(),contracts(Path(sys.argv[2]).read_text())),end='')
