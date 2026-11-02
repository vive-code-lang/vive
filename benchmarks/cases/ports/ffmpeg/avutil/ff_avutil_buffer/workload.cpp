#include "bench.hpp"
#include <array>
#include <cstring>
namespace {
using Word=std::uint64_t;
using Op=bool(*)(Word,Word,Word,Word*);
struct Ref { void *buffer; std::uint8_t *data; std::size_t size; };
Word invoke(Op op,Word action,Word first,Word second=0) {
    Word result=UINT64_MAX;
    bench::require(op(action,first,second,&result),"AVBuffer operation refused");
    return result;
}
void unref(Op op,Ref *&ref) { invoke(op,2,reinterpret_cast<Word>(&ref)); }
}
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    auto op=reinterpret_cast<Op>(symbol);
    auto *base=reinterpret_cast<Ref *>(invoke(op,0,64,1));
    require(base && base->size==64 && invoke(op,3,reinterpret_cast<Word>(base)),"new buffer lacks unique storage");
    for(Word i=0;i<64;++i) {require(!base->data[i],"zero allocation was not clear");base->data[i]=i+1;}
    auto *clone=reinterpret_cast<Ref *>(invoke(op,1,reinterpret_cast<Word>(base)));
    require(clone && clone!=base && clone->data==base->data && !invoke(op,3,reinterpret_cast<Word>(base)),"clone lost alias or reference count");
    require(!invoke(op,4,reinterpret_cast<Word>(&clone)) && clone->data!=base->data && !std::memcmp(clone->data,base->data,64),
            "copy-on-write lost the original buffer image");
    clone->data[0]=91;require(base->data[0]==1,"detached clone still aliases the original");
    unref(op,clone);unref(op,base);
    require(!base && !clone && !invoke(op,0,UINT64_MAX) && !invoke(op,2,0),"allocation or empty unref returned a live reference");
    Ref *slot=nullptr;
    require(!invoke(op,5,reinterpret_cast<Word>(&slot),32) && slot && slot->size==32,"resize into empty slot failed");
    for(Word i=0;i<32;++i) slot->data[i]=3+i;
    auto *view=reinterpret_cast<Ref *>(invoke(op,1,reinterpret_cast<Word>(slot)));
    require(!invoke(op,5,reinterpret_cast<Word>(&slot),64) && slot->size==64 && slot->data!=view->data &&
            !std::memcmp(slot->data,view->data,32),"shared resize damaged prefix or aliases");
    require(invoke(op,5,reinterpret_cast<Word>(&slot),UINT64_MAX)==1 && slot->size==64 &&
            !std::memcmp(slot->data,view->data,32),"failed resize lost the original reference");
    require(!invoke(op,6,reinterpret_cast<Word>(&slot),reinterpret_cast<Word>(view)) && slot->data==view->data,
            "different-owner replacement did not retain its source");
    view->data+=3;view->size-=3;
    require(!invoke(op,6,reinterpret_cast<Word>(&slot),reinterpret_cast<Word>(view)) &&
            slot->data==view->data && slot->size==29,"same-owner replacement lost a sliced view");
    require(!invoke(op,6,reinterpret_cast<Word>(&slot)) && !slot,"replacement with null did not release the slot");
    unref(op,view);
    Word untouched=UINT64_MAX;
    require(!op(8,0,0,&untouched) && untouched==UINT64_MAX,"invalid buffer operation changed output");
    base=reinterpret_cast<Ref *>(invoke(op,0,256,1));
    invoke(op,5,reinterpret_cast<Word>(&slot),128);slot->data[0]=7;
    auto sample=measure(s,[&](Word i)->Word{
        if(s.shape=="allocate" || s.shape=="allocate-zero") {
            auto *ref=reinterpret_cast<Ref *>(invoke(op,0,256,s.shape=="allocate-zero"));
            require(ref,"allocation failed");ref->data[i%256]=i;Word value=ref->data[i%256];unref(op,ref);return value;
        }
        if(s.shape=="mask-gated" || s.shape=="mask-ungated") {
            std::array<Ref *,64> slots{};
            for(Word j=0;j<6;++j) slots[(i+j*11)%64]=reinterpret_cast<Ref *>(invoke(op,1,reinterpret_cast<Word>(base)));
            for(auto &ref:slots) if(ref || s.shape=="mask-ungated") unref(op,ref);
            return invoke(op,3,reinterpret_cast<Word>(base));
        }
        if(s.shape=="resize-unique") {
            invoke(op,5,reinterpret_cast<Word>(&slot),256);invoke(op,5,reinterpret_cast<Word>(&slot),128);
            return slot->size+slot->data[0];
        }
        if(s.shape=="resize-shared") {
            auto *ref=reinterpret_cast<Ref *>(invoke(op,1,reinterpret_cast<Word>(base)));
            invoke(op,5,reinterpret_cast<Word>(&ref),384);Word value=ref->size+ref->data[0];unref(op,ref);return value;
        }
        if(s.shape=="replace") {
            Ref *dst=nullptr;Word address=reinterpret_cast<Word>(&dst);
            invoke(op,6,address,reinterpret_cast<Word>(base));invoke(op,6,address,reinterpret_cast<Word>(slot));
            Word value=dst->size+dst->data[0];invoke(op,6,address);return value;
        }
        require(s.shape=="clone" || s.shape=="cow","unknown AVBuffer shape");
        auto *ref=reinterpret_cast<Ref *>(invoke(op,1,reinterpret_cast<Word>(base)));
        if(s.shape=="cow") invoke(op,4,reinterpret_cast<Word>(&ref));
        Word value=ref->size+invoke(op,3,reinterpret_cast<Word>(ref));unref(op,ref);return value;
    });
    unref(op,slot);unref(op,base);return sample;
}
