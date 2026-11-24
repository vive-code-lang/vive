"""C observer factories extracted from the record receiver at 948344a7d."""
import json
import re

MAX_WORD = (1 << 64) - 1


def require(value, message):
    if not value:
        raise ValueError(message)


def word(value):
    require(type(value) is int or isinstance(value, str) and re.fullmatch(r'0|[1-9][0-9]*', value), 'require exact canonical integer word')
    result = int(value)
    require(0 <= result <= MAX_WORD, 'word outside uint64')
    return result


def pointer_header(plans):
    lines = ['#include <stdbool.h>', '#include <stdint.h>', '/* Authored test prototypes from independent logical word counts, not a product header. */']
    for entry, plan in plans.items():
        args = ['uint64_t x' + str(i) for i in range(plan['inputs'])]
        args += ['uint64_t *out' + str(i) for i in range(plan['outputs'])]
        lines.append('bool vive_r411_' + entry + '(' + ','.join(args) + ');')
    return '\n'.join(lines) + '\n'


def value_binding(header, symbol, plan):
    text = header.read_text()
    prototype = re.search(r'struct\s+(\w+)\s+' + re.escape(symbol) + r'\s*\(([^;]*)\)\s*;', text)
    require(prototype is not None, 'generated value-root prototype missing')
    tag, args = prototype.groups(); arguments = [a.strip() for a in args.split(',') if a.strip() and a.strip() != 'void']
    require(len(arguments) == plan['inputs'] and all(re.fullmatch(r'uint64_t\s+\w+', a) for a in arguments), 'generated input word arity/type changed')
    body = re.search(r'struct\s+' + re.escape(tag) + r'\s*\{([^}]*)\}\s*;', text, re.S)
    require(body is not None and re.search(r'\bbool\s+ok\s*;', body[1]), 'generated status carrier missing')
    fields = re.findall(r'\buint64_t\s+(\w+)\s*;', body[1])
    require(fields == ['out_' + name for name in plan['output_formals']], 'generated payload fields differ from validated formal positions')
    return dict(symbol=symbol, struct=tag, fields=fields, header=header.name)


def consumer(cases, plans, *, bindings=None, misuses=()):
    includes = ['#include <stdint.h>', '#include <stdbool.h>', '#include <stdio.h>']
    includes += ['#include "' + name + '"' for name in dict.fromkeys(b['header'] for b in bindings.values())] if bindings else ['#include "pointer-contract.h"']
    lines = [*includes, '#define CHECK(x) do {if (!(x)) {fprintf(stderr,"check failed at line %d\\n",__LINE__);return 1;}} while(0)', 'int main(void) {']
    def record(case_id, count):
        fmt = json.dumps(dict(id=case_id))[:-1] + ',"ok":%s,"words":[' + ','.join(['%llu'] * count) + ']}\n'
        return 'printf(' + json.dumps(fmt) + ',ok?"true":"false",' + ','.join('(unsigned long long)words[' + str(i) + ']' for i in range(count)) + ');'
    for case in cases:
        entry = case['entry']; plan = plans[entry]; n = plan['outputs']
        args = [f'UINT64_C({word(v)})' for v in case['flat_inputs']]
        require(len(args) == plan['inputs'], 'manual input word count changed')
        wanted = case['expected']['value_root' if bindings else 'pointer_root']
        require(len(wanted['words']) == n, 'manual result word count changed')
        lines += ['{']
        if bindings:
            bound = bindings[entry]
            lines += ['struct ' + bound['struct'] + ' value=' + bound['symbol'] + '(' + ','.join(args) + ');', 'bool ok=value.ok;',
                      'uint64_t words[]={' + ','.join('value.' + f for f in bound['fields']) + '};']
        else:
            lines += ['uint64_t words[]={' + ','.join('UINT64_C(' + str(987654321 + i) + ')' for i in range(n)) + '};',
                      'bool ok=vive_r411_' + entry + '(' + ','.join([*args, *('&words[' + str(i) + ']' for i in range(n))]) + ');']
        lines += [record(case['id'], n), 'CHECK(ok==' + str(wanted['ok']).lower() + ');']
        lines += [f'CHECK(words[{i}]==UINT64_C({word(value)}));' for i, value in enumerate(wanted['words'])]
        lines += ['}']
    for misuse in misuses:
        args = [f'UINT64_C({word(v)})' for v in misuse['flat_inputs']]
        outputs = ['words', 'NULL'] if misuse['id'] == 'null-second-result' else ['words', 'words']
        lines += ['{', 'uint64_t words[]={UINT64_C(987654321)};',
            'bool ok=vive_r411_project(' + ','.join([*args, *outputs]) + ');', record(misuse['id'], 1),
            'CHECK(!ok && words[0]==UINT64_C(987654321));', '}']
    return '\n'.join([*lines, 'return 0;', '}']) + '\n'
