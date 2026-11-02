#include "corpus.hpp"
using namespace format;
using Kernel=bool (*)(Byte *,std::size_t,Word,Word,Word,Word,Word,Word,Word *);
struct Cue { Word ticks,cluster,relative; std::vector<Byte> encoded; };
bench::Sample bench::exercise(void *symbol,const Settings &s) {
    const auto kernel=reinterpret_cast<Kernel>(symbol);
    // Physical CuePoint elements from audio_first_eof-file-vive.mkv.
    const std::array<Cue,3> cues{{
        {0,688,9,{0xbb,0x8f,0xb3,0x81,0,0xb7,0x8a,0xf7,0x81,1,0xf1,0x82,2,0xb0,0xf0,0x81,9}},
        {501,12793,10,{0xbb,0x90,0xb3,0x82,1,0xf5,0xb7,0x8a,0xf7,0x81,1,0xf1,0x82,0x31,0xf9,0xf0,0x81,10}},
        {1001,12793,1369,{0xbb,0x91,0xb3,0x82,3,0xe9,0xb7,0x8b,0xf7,0x81,1,0xf1,0x82,0x31,0xf9,0xf0,0x82,5,0x59}},
    }};
    std::array<Byte,64> buffer{}; Word written=0;
    auto call=[&](const Cue &cue,std::size_t capacity) {
        const Word start=52+cue.cluster,size_at=start+4,block=size_at+8+cue.relative;
        return kernel(buffer.data(),capacity,1,cue.ticks,44,start,size_at,block,&written);
    };
    for (const auto &cue:cues) {
        buffer.fill(0xa5);
        require(call(cue,buffer.size()) && written==cue.encoded.size() &&
                std::equal(cue.encoded.begin(),cue.encoded.end(),buffer.begin()) && buffer[written]==0xa5,
                "incorrect CuePoint bytes");
    }
    written=97; buffer.fill(0xa5);
    require(!call(cues[0],1) && written==97 && buffer[0]==0xbb && buffer[1]==0xa5,
            "short CuePoint write lost its prefix");
    return measure(s,[&](Word i) {
        const bool ok=call(cues[(s.seed+i)%cues.size()],buffer.size());
        return written+buffer[written-1]+ok;
    });
}
