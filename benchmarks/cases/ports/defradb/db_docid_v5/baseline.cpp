// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <algorithm>
#include <array>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <cstring>

namespace {
using Byte = std::uint8_t;
using Word = std::uint32_t;
using State = std::array<Word,5>;

Word read_word(const Byte *p) {
    return Word(p[0])<<24 | Word(p[1])<<16 | Word(p[2])<<8 | p[3];
}
void write_word(Byte *p, Word value) {
    for (unsigned i=0; i<4; ++i) p[i] = Byte(value >> (24-8*i));
}
void write_long(Byte *p, std::uint64_t value) {
    write_word(p,Word(value>>32));
    write_word(p+4,Word(value));
}

void compress(State &state, Byte *block) {
    std::array<Word,80> schedule;
    for (unsigned i=0; i<16; ++i) schedule[i] = read_word(block+4*i);
    for (unsigned i=16; i<80; ++i)
        schedule[i] = std::rotl(schedule[i-3]^schedule[i-8]^schedule[i-14]^schedule[i-16],1);
    auto [a,b,c,d,e] = state;
    for (unsigned i=0; i<80; ++i) {
        Word mix, constant;
        if (i<20) { mix=(b&c)|(~b&d); constant=0x5a827999; }
        else if (i<40) { mix=b^c^d; constant=0x6ed9eba1; }
        else if (i<60) { mix=(b&c)|(b&d)|(c&d); constant=0x8f1bbcdc; }
        else { mix=b^c^d; constant=0xca62c1d6; }
        Word next=std::rotl(a,5)+mix+e+constant+schedule[i];
        e=d; d=c; c=std::rotl(b,30); b=a; a=next;
    }
    State final{a,b,c,d,e};
    for (unsigned i=0; i<state.size(); ++i) state[i]+=final[i];
    for (unsigned i=0; i<16; ++i) write_word(block+4*i,schedule[i+64]);
}

void update(State &state, Byte *block, std::size_t &used, const Byte *input, std::size_t length) {
    while (length) {
        auto copied=std::min(64-used,length);
        std::memcpy(block+used,input,copied);
        used+=copied; input+=copied; length-=copied;
        if (used==64) { compress(state,block); used=0; }
    }
}
} // namespace

extern "C" bool cpp_stored_docid_v5(const Byte *ns, std::size_t ns_len,
    const Byte *name, std::size_t name_len, Byte *context, std::size_t context_len,
    Byte *digest, std::size_t digest_len) {
    if (ns_len!=16 || context_len<92 || digest_len<20) return false;
    State state{0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0};
    Byte *block=context+28;
    std::size_t used=0;
    update(state,block,used,ns,ns_len);
    update(state,block,used,name,name_len);
    std::uint64_t length=ns_len+name_len;
    block[used++]=0x80;
    if (used>56) {
        std::fill(block+used,block+64,0);
        compress(state,block);
        used=0;
    }
    std::fill(block+used,block+56,0);
    write_long(block+56,8*length);
    compress(state,block);
    for (unsigned i=0; i<state.size(); ++i) write_word(context+4*i,state[i]);
    write_long(context+20,length);
    std::memcpy(digest,context,20);
    digest[6]=(digest[6]&15)|80;
    digest[8]=(digest[8]&63)|128;
    return true;
}
