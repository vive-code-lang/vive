// SPDX-License-Identifier: LGPL-2.1-or-later
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <new>
namespace {
using Word=std::uint64_t;
struct Buffer { std::atomic<unsigned> refs{1}; std::uint8_t *data; bool reallocatable; };
struct Ref { Buffer *buffer; std::uint8_t *data; std::size_t size; };
Ref *allocate(Word size,bool zero,bool reallocatable=false) {
    if(size>PTRDIFF_MAX) return nullptr;
    auto data=static_cast<std::uint8_t *>(zero ? std::calloc(1,size?size:1) : std::malloc(size?size:1));
    if(!data) return nullptr;
    auto *buffer=new(std::nothrow) Buffer{{1},data,reallocatable};
    auto *ref=buffer?new(std::nothrow) Ref{buffer,data,size}:nullptr;
    if(!ref) { delete buffer; std::free(data); }
    return ref;
}
void release(Buffer *b) {
    if(b->refs.fetch_sub(1,std::memory_order_acq_rel)==1) { std::free(b->data);delete b; }
}
Ref *clone(Ref *src) {
    auto *fresh=new(std::nothrow) Ref(*src);
    if(fresh) src->buffer->refs.fetch_add(1,std::memory_order_relaxed);
    return fresh;
}
void drop(Ref **slot) {
    if(slot && *slot) { auto *old=*slot;*slot=nullptr;auto *header=old->buffer;delete old;release(header); }
}
Word copy(Ref *old,Word size,bool reallocatable) {
    auto *fresh=allocate(size,false,reallocatable);
    if(!fresh) return 1;
    std::memcpy(fresh->data,old->data,old->size<size?old->size:size);
    auto *previous=old->buffer;*old=*fresh;delete fresh;release(previous);
    return 0;
}
}
extern "C" bool operation(Word op,Word a,Word b,Word *out) {
    auto *ref=reinterpret_cast<Ref *>(a);
    switch(op) {
    case 0: *out=reinterpret_cast<Word>(allocate(a,b!=0)); return true;
    case 1: *out=reinterpret_cast<Word>(clone(ref));return true;
    case 2: drop(reinterpret_cast<Ref **>(a));*out=0;return true;
    case 3: *out=ref->buffer->refs.load()==1;return true;
    case 4: {
        auto *old=*reinterpret_cast<Ref **>(a);
        *out=old->buffer->refs.load()==1?0:copy(old,old->size,false);return true;
    }
    case 5: {
        auto **slot=reinterpret_cast<Ref **>(a);auto *old=*slot;
        if(!old) { *slot=allocate(b,false,true);*out=!*slot;return true; }
        if(old->size==b) { *out=0;return true; }
        if(!old->buffer->reallocatable || old->buffer->refs.load()!=1 || old->buffer->data!=old->data) {
            *out=copy(old,b,true);return true;
        }
        auto *data=b>PTRDIFF_MAX?nullptr:static_cast<std::uint8_t *>(std::realloc(old->data,b?b:1));
        if(data) {old->buffer->data=old->data=data;old->size=b;}
        *out=!data;return true;
    }
    case 6: {
        auto **slot=reinterpret_cast<Ref **>(a);auto *source=reinterpret_cast<Ref *>(b);
        if(!source) drop(slot);
        else if(*slot && (*slot)->buffer==source->buffer) **slot=*source;
        else {
            auto *fresh=clone(source);
            if(!fresh) {*out=1;return true;}
            drop(slot);*slot=fresh;
        }
        *out=0;return true;
    }
    default:return false;
    }
}
