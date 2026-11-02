#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Count AArch64 instructions on captured VP6 calls using the linked four-arm benchmark libraries."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import struct
import subprocess

IMAGE = 0x01000000
DATA = 0x20000000
STACK = 0x30000000
RETURN = 0x40000000
SLOT = 0x100000
WORD = (1 << 64) - 1


def pointer(index):
    return DATA + index*SLOT


def vector_calls(path):
    header, *records = path.read_text().splitlines()
    stride, kind_offset, motion_offset, owner_stride, *values = map(int, header.split()[1:])
    deltas = values[:24]
    offsets = bytes(value & 255 for value in deltas)
    owners = bytearray(10*owner_stride)
    for index, owner in enumerate(values[24:]):
        owners[index*owner_stride] = owner
    for record in records:
        width, height, row, col, ref, prior, rank, ctx, first, second, *neighbors = map(int, record.split()[1:])
        grid = bytearray(width*height*stride)
        for index in range(12):
            kind, motion = neighbors[2*index:2*index+2]
            if kind >= 0:
                dx, dy = deltas[2*index:2*index+2]
                start = ((row+dy)*width+col+dx)*stride
                grid[start+kind_offset] = kind
                struct.pack_into('<I', grid, start+motion_offset, motion)
        buffers = [bytes(grid), offsets, bytes(owners), bytes(8), bytes(8), bytes(8)]
        args = [pointer(0), len(grid), pointer(1), len(offsets), pointer(2), len(owners),
                width, height, row, col, ref, stride, kind_offset, motion_offset, owner_stride, prior,
                pointer(3), 8, pointer(4), pointer(5)]
        expected = {3: struct.pack('<II', first, second), 4: struct.pack('<Q', rank), 5: struct.pack('<Q', ctx)}
        yield 'previous' if ref == 1 else 'golden', args, buffers, expected


def diagonal_calls(path):
    record = struct.Struct('<i4h4h121s64s')
    for stride, *fields in record.iter_unpack(path.read_bytes()[8:]):
        horizontal, vertical = fields[:4], fields[4:8]
        pixels, historical = fields[8:]
        pitch = abs(stride)
        first, output = (10*pitch, 7*pitch) if stride < 0 else (0, 0)
        source = bytearray([0xb5])*(10*pitch+11)
        dest = bytearray([0xcd])*(7*pitch+8)
        scratch = bytearray(88)
        for y in range(11):
            row = pixels[y*11:y*11+11]
            start = first+y*stride
            source[start:start+11] = row
            for x in range(8):
                total = 64 + sum(weight*row[x+k] for k, weight in enumerate(horizontal))
                scratch[y*8+x] = max(0, min(255, total >> 7))
        result = dest.copy()
        for y in range(8):
            start = output+y*stride
            result[start:start+8] = historical[y*8:y*8+8]
        args = [pointer(0), len(source), pointer(1), len(dest), pointer(2), 88,
                first, output, stride, *horizontal, *vertical]
        yield 'negative' if stride < 0 else 'positive', args, [bytes(source), bytes(dest), bytes(88)], {
            1: bytes(result), 2: bytes(scratch)}


def load_image(path, symbol):
    from unicorn import Uc, UC_ARCH_ARM64, UC_MODE_ARM

    data = path.read_bytes()
    if struct.unpack_from('<II', data) != (0xfeedfacf, 0x0100000c):
        raise ValueError(f'{path} must be a thin arm64 Mach-O library')
    cpu = Uc(UC_ARCH_ARM64, UC_MODE_ARM)
    position = 32
    commands, = struct.unpack_from('<I', data, 16)
    for _ in range(commands):
        command, size = struct.unpack_from('<II', data, position)
        if command == 0x19:  # LC_SEGMENT_64
            name, address, extent, offset, length = struct.unpack_from('<16sQQQQ', data, position+8)
            if extent and name.rstrip(b'\0') != b'__PAGEZERO':
                cpu.mem_map(IMAGE+address, (extent+4095) & ~4095)
                if length:
                    cpu.mem_write(IMAGE+address, data[offset:offset+length])
        position += size
    symbols = subprocess.check_output(['nm', '-n', path], text=True).splitlines()
    entry = next(int(line.split()[0], 16) for line in symbols if line.endswith(' _'+symbol))
    cpu.mem_map(DATA, 8*SLOT)
    cpu.mem_map(STACK, 0x20000)
    cpu.mem_map(RETURN, 4096)
    return cpu, IMAGE+entry


def profile(path, symbol, calls):
    from capstone import Cs, CS_ARCH_ARM64, CS_MODE_ARM
    from unicorn import UC_HOOK_CODE, UC_HOOK_MEM_READ, UC_HOOK_MEM_WRITE
    from unicorn.arm64_const import UC_ARM64_REG_SP, UC_ARM64_REG_X0, UC_ARM64_REG_X30

    cpu, entry = load_image(path, symbol)
    decode = Cs(CS_ARCH_ARM64, CS_MODE_ARM)
    stack = STACK+0x10000
    instructions = {}
    groups = {}
    visits = Counter()
    events = Counter()
    first_read = None

    def visit(cpu, address, size, data):
        visits[address] += 1
        events['instructions'] += 1

    def read(cpu, kind, address, size, value, data):
        nonlocal first_read
        if DATA <= address < DATA+8*SLOT:
            events['memory_reads'] += 1
            if first_read is None:
                first_read = events['instructions']-1

    def write(cpu, kind, address, size, value, data):
        if DATA <= address < DATA+8*SLOT:
            events['memory_writes'] += 1

    cpu.hook_add(UC_HOOK_CODE, visit)
    cpu.hook_add(UC_HOOK_MEM_READ, read)
    cpu.hook_add(UC_HOOK_MEM_WRITE, write)
    for shape, args, buffers, expected in calls:
        visits.clear()
        events.clear()
        first_read = None
        for index, buf in enumerate(buffers):
            cpu.mem_write(pointer(index), buf)
        cpu.reg_write(UC_ARM64_REG_SP, stack)
        cpu.reg_write(UC_ARM64_REG_X30, RETURN)
        for index, value in enumerate(args[:8]):
            cpu.reg_write(UC_ARM64_REG_X0+index, value & WORD)
        tail = [value & WORD for value in args[8:]]
        cpu.mem_write(stack, struct.pack('<'+'Q'*len(tail), *tail))
        cpu.emu_start(entry, RETURN, count=100000)
        if cpu.reg_read(UC_ARM64_REG_X0) != 1:
            raise ValueError(f'{path} refused a captured {shape} call')
        for index, answer in expected.items():
            if cpu.mem_read(pointer(index), len(answer)) != answer:
                raise ValueError(f'{path} changed capture output {index} for {shape}')
        group = groups.setdefault(shape, {'calls': 0, 'instructions': 0, 'branches': 0,
            'memory_reads': 0, 'memory_writes': 0, 'before_first_input_read': 0, 'SIMD': 0,
            'opcodes': Counter(), 'pc': Counter()})
        group['calls'] += 1
        group['before_first_input_read'] += first_read
        for event, count in events.items():
            group[event] += count
        for address, count in visits.items():
            if address not in instructions:
                instructions[address] = next(decode.disasm(bytes(cpu.mem_read(address, 4)), address))
            op = instructions[address]
            group['opcodes'][op.mnemonic] += count
            group['pc'][hex(address-entry)] += count
            if op.mnemonic.startswith(('b.', 'cb', 'tb')) or op.mnemonic in ('b', 'br', 'bl', 'blr', 'ret'):
                group['branches'] += count
            if re.search(r'\bv\d+\.', op.op_str):
                group['SIMD'] += count
    return groups


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('family', choices=('vp56', 'diagonal'))
    parser.add_argument('--native', type=Path, required=True)
    parser.add_argument('--input', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    name = 'video_vp56_predictor' if args.family == 'vp56' else 'video_vp6_diagonal'
    calls = list(vector_calls(args.input) if args.family == 'vp56' else diagonal_calls(args.input))
    results = {}
    for arm in ('before', 'after', 'cpp', 'rust'):
        symbol = ('vive_bench' if arm in ('before', 'after') else arm)+'_'+name
        results[arm] = profile(args.native/(arm+'.dylib'), symbol, calls)
    args.output.write_text(json.dumps(results, indent=2)+'\n')


if __name__ == '__main__':
    main()
