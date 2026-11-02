// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "bench.hpp"
#include "parent_block.hpp"
#include <array>
#include <vector>

namespace {
using Word = std::uint64_t;
using Byte = std::uint8_t;
using Write = bool (*)(Word, Word, Byte *, std::size_t, Word *);
struct Head { Word major, value; std::vector<Byte> bytes; };

std::vector<Head> parent_heads() {
    std::vector<Head> heads;
    for (std::size_t i = 0; i < parent_block.size();) {
        const auto start = i;
        const Byte first = parent_block[i++], major = first >> 5, tag = first & 31;
        Word value = tag;
        if (tag >= 24) {
            value = 0;
            for (int j = 0; j < (1 << (tag - 24)); ++j) value = (value << 8) | parent_block[i++];
        }
        heads.push_back({major, value, {parent_block.begin() + start, parent_block.begin() + i}});
        if (major == 2 || major == 3) i += value;
    }
    return heads;
}

void check(Write write, const Head &head) {
    std::array<Byte, 11> output;
    output.fill(0xa5);
    Word written = UINT64_MAX;
    bench::require(write(head.major, head.value, output.data() + 1, 9, &written) &&
                   written == head.bytes.size(), "incorrect CBOR head length or status");
    auto expected = std::array<Byte, 11>{};
    expected.fill(0xa5);
    std::copy(head.bytes.begin(), head.bytes.end(), expected.begin() + 1);
    bench::require(output == expected, "incorrect CBOR head or changed suffix");
    output.fill(0xa5);
    const auto pristine = output;
    written = UINT64_MAX;
    bench::require(!write(head.major, head.value, output.data() + 1, head.bytes.size() - 1, &written) &&
                   written == UINT64_MAX && output == pristine, "short CBOR view changed outputs");
}
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    require(settings.shape == "canonical-parent", "unknown DAG-CBOR workload");
    const auto write = reinterpret_cast<Write>(symbol);
    const auto heads = parent_heads();
    require(heads.size() == 31, "wrong parent fixture");
    for (const auto &head : heads) check(write, head);
    for (const Head &head : std::vector<Head>{{2,255,{0x58,0xff}}, {0,256,{0x19,1,0}},
            {1,65536,{0x3a,0,1,0,0}}, {0,UINT64_MAX,{0x1b,255,255,255,255,255,255,255,255}}})
        check(write, head);
    alignas(Word) std::array<Byte, 16> buffer{};
    Word used = UINT64_MAX;
    const auto pristine = buffer;
    require(!write(7, 0, buffer.data(), buffer.size(), &used) &&
            !write(0, 0, nullptr, 1, &used) && !write(0, 0, buffer.data(), buffer.size(), nullptr) &&
            !write(0, 0, buffer.data(), buffer.size(), reinterpret_cast<Word *>(buffer.data() + 8)) &&
            used == UINT64_MAX && buffer == pristine, "invalid CBOR head accepted");
    return measure(settings, [&](Word) {
        Word digest = 0;
        for (const auto &head : heads) {
            Word n = 0;
            const bool ok = write(head.major, head.value, buffer.data(), 9, &n);
            digest += n + buffer[0] + ok;
        }
        return digest;
    });
}
