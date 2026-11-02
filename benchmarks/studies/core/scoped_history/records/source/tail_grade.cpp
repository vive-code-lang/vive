// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "record_workload.hpp"
#include <cstdio>

using records::Byte;
using records::Leaf;
using records::Result;
using records::Word;

#define FIELD(arm, name) extern "C" bool arm##_##name(const Byte *, std::size_t, const Byte *, std::size_t, Word, Word, Word *);
#define THREE(arm) FIELD(arm, last_field) FIELD(arm, root_partial) FIELD(arm, last_record)
THREE(base) THREE(room) THREE(opt) THREE(rust) THREE(cpp)
#define LINKS(arm) extern "C" bool arm##_links(const Byte *, std::size_t, Word *);
LINKS(base) LINKS(room) LINKS(opt) LINKS(rust) LINKS(cpp)

int main() {
    const Leaf functions[][3] = {
        {base_last_field, base_root_partial, base_last_record},
        {room_last_field, room_root_partial, room_last_record},
        {opt_last_field, opt_root_partial, opt_last_record},
        {rust_last_field, rust_root_partial, rust_last_record},
        {cpp_last_field, cpp_root_partial, cpp_last_record},
    };
    const records::Links validators[] = {base_links, room_links, opt_links, rust_links, cpp_links};
    Word state = 915537;
    auto next = [&] {
        state = state * UINT64_C(6364136223846793005) + UINT64_C(1442695040888963407);
        return state ^ (state >> 31);
    };
    for (unsigned frame = 0; frame < 12000; ++frame) {
        std::vector<Byte> data(next() % 901);
        for (auto &byte : data) byte = Byte(next());
        auto p = next() % 8;
        Word start = p == 0 ? UINT64_MAX : p == 1 ? UINT64_MAX-1 : p == 2 ? data.size() : next()%37;
        auto l = next() % 7;
        Word limit = l == 0 ? UINT64_MAX : l == 1 ? start : l == 2 ? data.size() : next()%1100;
        bool valid = !data.empty();
        for (std::size_t at = 0; valid && at < data.size(); at += 12) {
            const auto remaining = data.size() - at;
            valid = remaining >= 4 && remaining - 4 >= 8;
        }
        for (auto validate : validators) {
            Word value = 17;
            if (!validate(data.data(),data.size(),&value) || value != Word(valid)) return 1;
        }
        const Word expected[] = {
            records::reference<Result::field>(data.data(),data.size(),start,limit),
            records::reference<Result::cursor>(data.data(),data.size(),start,limit),
            records::reference<Result::record>(data.data(),data.size(),start,limit),
        };
        for (const auto &arm : functions) {
            for (unsigned root = 0; root < 3; ++root) {
                Word value = 17;
                if (!arm[root](data.data(),data.size(),nullptr,0,start,limit,&value) || value != expected[root]) {
                    std::fprintf(stderr,"wrong field at frame %u, root %u\n",frame,root);
                    return 1;
                }
            }
        }
    }
    std::puts("48000 scalar results per arm");
}
