#include "corpus.hpp"

using mkv::AccessUnit;
using mkv::Word;
using Kernel = bool (*)(Word, Word, Word, Word, Word, Word *);

static uint8_t *restore_flac(const AccessUnit &packet) {
    auto *bytes = static_cast<uint8_t *>(mkv_memory(packet.bytes.size()+64));
    bench::require(bytes != nullptr, "cannot allocate transformed frame");
    bytes[0] = 0xff;
    std::memcpy(bytes+1, packet.bytes.data()+1, packet.bytes.size()-1);
    std::memset(bytes+packet.bytes.size(), 0, 64);
    return bytes;
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    auto acquire = reinterpret_cast<Kernel>(symbol);
    auto packets = mkv::read_packets();
    const bool share = settings.shape == "borrowed-block";
    if (!share) {
        packets.erase(std::remove_if(packets.begin(), packets.end(), [](const auto &p) { return p.track != 1; }),
                      packets.end());
        for (const auto &p : packets) require(!p.bytes.empty() && p.bytes[0] == 0xff, "invalid captured FLAC prefix");
    }
    std::vector<MkvRef *> original;
    for (const auto &p : packets) {
        auto *ref = mkv_adopt(mkv::padded(p), p.bytes.size()+64);
        require(ref != nullptr, "cannot build original block");
        original.push_back(ref);
    }
    for (std::size_t i=0; i<packets.size(); ++i) {
        const auto &p = packets[i];
        auto *block = original[i];
        Word ref=17;
        require(acquire(reinterpret_cast<Word>(block),reinterpret_cast<Word>(block->data),p.bytes.size(),64,1,&ref),
                "share refused");
        auto *held=reinterpret_cast<MkvRef *>(ref);
        require(held->buffer==block->buffer && block->buffer->references==2, "borrowed frame did not share ownership");
        mkv_drop(held);
        require(acquire(reinterpret_cast<Word>(block),0,p.bytes.size(),64,0,&ref) && !ref &&
                block->buffer->references==1, "skipped frame retained the block");
        block->buffer->refuse_share=true;
        ref=17;
        require(!acquire(reinterpret_cast<Word>(block),0,p.bytes.size(),64,1,&ref) && ref==17 &&
                block->buffer->references==1, "refusal changed output or block");
        block->buffer->refuse_share=false;
        auto *data=mkv::padded(p);
        require(acquire(0,reinterpret_cast<Word>(data),p.bytes.size(),64,1,&ref), "adoption refused");
        held=reinterpret_cast<MkvRef *>(ref);
        require(held->data==data && held->size==p.bytes.size()+64 &&
                !std::memcmp(held->data,p.bytes.data(),p.bytes.size()), "wrong adopted span");
        mkv_drop(held);
        require(acquire(0,reinterpret_cast<Word>(mkv::padded(p)),p.bytes.size(),64,0,&ref) && !ref,
                "skipped transformed frame was published");
    }
    auto result=measure(settings,[&](Word call) {
        const std::size_t i=(call+settings.seed)%packets.size();
        const auto &p=packets[i];
        Word ref=0;
        const Word data=reinterpret_cast<Word>(share ? original[i]->data : restore_flac(p));
        if (!acquire(share ? reinterpret_cast<Word>(original[i]) : 0,data,p.bytes.size(),64,1,&ref))
            throw std::runtime_error("measured frame refused");
        auto *held=reinterpret_cast<MkvRef *>(ref);
        const Word checksum=held->size + held->data[0] + held->data[p.bytes.size()-1];
        mkv_drop(held);
        return checksum;
    });
    for (auto *ref:original) mkv_drop(ref);
    return result;
}
