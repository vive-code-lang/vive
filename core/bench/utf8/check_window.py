"""Check the emitted eight-byte predicate against all concatenations of UTF-8 scalars."""
from functools import cache
from pathlib import Path
import operator
import os
import subprocess
import tempfile

import llvmlite.binding as llvm
import z3


CORE = Path(__file__).resolve().parents[2]
# Unicode scalar encodings from RFC 3629, including the overlong, surrogate
# and maximum-code-point boundaries. A complete block is a concatenation.
CONT = (0x80, 0xbf)
ENCODINGS = [
    [(0x00, 0x7f)], [(0xc2, 0xdf), CONT], [(0xe0, 0xe0), (0xa0, 0xbf), CONT],
    [(0xe1, 0xec), CONT, CONT], [(0xed, 0xed), (0x80, 0x9f), CONT],
    [(0xee, 0xef), CONT, CONT], [(0xf0, 0xf0), (0x90, 0xbf), CONT, CONT],
    [(0xf1, 0xf3), CONT, CONT, CONT], [(0xf4, 0xf4), (0x80, 0x8f), CONT, CONT],
]


def complete_scalars(word):
    octets = [z3.Extract(63-8*i, 56-8*i, word) for i in range(8)]

    @cache
    def suffix(start):
        if start == 8:
            return z3.BoolVal(True)
        ways = []
        for form in ENCODINGS:
            end = start + len(form)
            if end <= 8:
                tests = [z3.And(z3.UGE(b, low), z3.ULE(b, high))
                         for b, (low, high) in zip(octets[start:end], form)]
                ways.append(z3.And(*tests, suffix(end)))
        return z3.Or(*ways)
    return suffix(0)


def lowered_predicate(fn, word):
    """Interpret the acyclic integer SSA in this scalar export, including poison flags."""
    args = list(fn.arguments)
    assert len(args) == 1 and str(args[0].type) == 'i64'
    values = {args[0].name: word}
    edges = {}
    accepts, invalid = [], []
    binary = {'and':operator.and_, 'or':operator.or_, 'xor':operator.xor,
              'shl':operator.lshift, 'lshr':z3.LShR, 'add':operator.add, 'sub':operator.sub}
    predicates = {'eq':operator.eq, 'ne':operator.ne, 'ult':z3.ULT, 'ule':z3.ULE,
                  'ugt':z3.UGT, 'uge':z3.UGE}

    def read(v):
        if not v.is_constant:
            return values[v.name]
        n = v.get_constant_value()
        return z3.BoolVal(bool(n)) if str(v.type) == 'i1' else z3.BitVecVal(n,v.type.type_width)

    for i, block in enumerate(fn.blocks):
        arrivals = [ok for (_, target), ok in edges.items() if target == block.name]
        if i and not arrivals:
            raise ValueError(f'expected forward, reachable block {block.name}')
        active = z3.Or(*arrivals) if i else z3.BoolVal(True)
        for ins in block.instructions:
            ops = list(ins.operands)
            op = ins.opcode
            if op in binary:
                a, b = map(read, ops)
                result = binary[op](a, b)
                flags = str(ins).split(f' = {op} ',1)[1].split(str(ops[0].type),1)[0].split()
                for flag in flags:
                    if flag in ('nuw','nsw'):
                        widen = z3.ZeroExt if flag == 'nuw' else z3.SignExt
                        w = a.size()
                        bad = widen(w,result) != binary[op](widen(w,a),widen(w,b))
                    elif flag == 'disjoint' and op == 'or':
                        bad = a & b != 0
                    elif flag == 'exact' and op == 'lshr':
                        bad = result << b != a
                    else:
                        raise ValueError(f'unsupported LLVM flag {ins}')
                    invalid.append(z3.And(active,bad))
                if op in ('shl','lshr'):
                    invalid.append(z3.And(active,z3.UGE(b,a.size())))
                values[ins.name] = result
            elif op == 'icmp':
                predicate = str(ins).split(' icmp ',1)[1].split()[0]
                values[ins.name] = predicates[predicate](*map(read,ops))
            elif op == 'br':
                if len(ops) == 1:
                    edges[block.name,ops[0].name] = active
                else:
                    test, no, yes = ops
                    edges[block.name,yes.name] = z3.And(active,read(test))
                    edges[block.name,no.name] = z3.And(active,z3.Not(read(test)))
            elif op == 'phi':
                alternatives = list(zip(ops,ins.incoming_blocks))
                value = read(alternatives[-1][0])
                for v, pred in reversed(alternatives[:-1]):
                    value = z3.If(edges[pred.name,block.name],read(v),value)
                values[ins.name] = value
            elif op == 'select':
                values[ins.name] = z3.If(*map(read,ops))
            elif op == 'ret':
                accepts.append(z3.And(active,read(ops[0])))
            else:
                raise ValueError(f'unsupported LLVM instruction {ins}')
    return z3.Or(*accepts), z3.Or(*invalid)


def main():
    with tempfile.TemporaryDirectory(prefix='vive-utf8-proof-') as tmp:
        path = Path(tmp).resolve()
        source = CORE/'std/utf8.vive'
        lines = source.read_text().splitlines()
        unit = path/'window.vive'
        unit.write_text('\n'.join('import '+os.path.relpath(source.parent/line[7:],path)
                                 if line.startswith('import ') else line for line in lines)
                        + '\nproc check_window in val w:word ok = err =\n  call utf8_complete_window w ?\n  return ok\nend\n')
        c = subprocess.check_output([CORE/'.lake/build/bin/nativeC','export',unit,'check_window','vive_window'])
        ir = subprocess.check_output([os.environ.get('CC','clang'),'-O1','-fno-vectorize','-fno-slp-vectorize',
                                      '-fno-discard-value-names','-I',CORE/'runtime','-x','c','-S',
                                      '-emit-llvm','-o','-','-'],input=c)
        module = llvm.parse_assembly(ir.decode())
        word = z3.BitVec('word',64)
        accepted, invalid = lowered_predicate(module.get_function('vive_window'),word)
        solver = z3.Solver()
        solver.add(z3.Or(invalid, accepted != complete_scalars(word)))
        answer = solver.check()
        if answer != z3.unsat:
            raise ValueError((answer, solver.model() if answer == z3.sat else solver.reason_unknown()))
        print(f'Z3 {z3.get_version_string()}: no counterexample or poison for any of the 2^64 input words')


if __name__ == '__main__':
    main()
