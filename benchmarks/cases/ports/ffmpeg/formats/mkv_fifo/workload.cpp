#include "corpus.hpp"

using mkv::AccessUnit;
using mkv::Word;
using Kernel = bool (*)(Word, Word, Word, Word, Word *);

static MkvPacket packet(const AccessUnit &source, bool referenced) {
    MkvPacket p;
    mkv_empty(&p);
    p.pts = p.dts = source.pts;
    p.track = static_cast<int>(source.track);
    p.size = static_cast<int>(source.bytes.size());
    if (referenced) {
        p.buf = mkv_adopt(mkv::padded(source), source.bytes.size()+64);
        bench::require(p.buf != nullptr, "cannot create captured packet");
        p.data = p.buf->data;
    } else {
        p.data = const_cast<uint8_t *>(source.bytes.data());
    }
    return p;
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    auto drain = reinterpret_cast<Kernel>(symbol);
    auto units = mkv::read_packets();
    std::vector<MkvPacket> sources;
    for (const auto &u : units) sources.push_back(packet(u,true));
    MkvPacket out[2];
    mkv_empty(&out[0]);
    mkv_empty(&out[1]);
    auto invoke = [&](MkvPacket &a, MkvPacket &b, Word &moved) {
        return drain(reinterpret_cast<Word>(&a),reinterpret_cast<Word>(&b),
                     reinterpret_cast<Word>(&out[0]),reinterpret_cast<Word>(&out[1]),&moved);
    };

    // The first insertion succeeds before the second packet-copy refusal.
    // Its external reference survives cleanup, and the failing source keeps its bytes.
    MkvPacket first=packet(units[0],true), refused=packet(units[1],false);
    MkvRef *external=mkv_hold(first.buf);
    refused.opaque=&refused;
    Word moved=19;
    require(!invoke(first,refused,moved) && moved==19 && !first.buf && !refused.buf &&
            refused.data==units[1].bytes.data() && external->buffer->references==1,
            "FIFO refusal lost packet ownership or published an output");
    mkv_drop(external);
    MkvPacket copied=packet(units[0],false), borrowed=packet(units[1],true);
    require(invoke(copied,borrowed,moved) && moved==2 && !copied.data && !borrowed.buf &&
            out[0].data!=units[0].bytes.data() &&
            !std::memcmp(out[0].data,units[0].bytes.data(),units[0].bytes.size()), "FIFO copy retry differs");
    mkv_drop(out[0].buf);
    mkv_drop(out[1].buf);
    for (std::size_t i=0; i+1<units.size(); ++i) {
        MkvRef *left=sources[i].buf, *right=sources[i+1].buf;
        require(invoke(sources[i],sources[i+1],moved) && moved==2 && !sources[i].buf && !sources[i+1].buf,
                "FIFO did not consume both sources");
        require(out[0].buf==left && out[1].buf==right && out[0].pts==static_cast<int64_t>(units[i].pts) &&
                out[1].track==static_cast<int32_t>(units[i+1].track), "FIFO order or packet fields differ");
        mkv_move(&sources[i],&out[0]);
        mkv_move(&sources[i+1],&out[1]);
    }
    auto result=measure(settings,[&](Word call) {
        const std::size_t i=(call+settings.seed)%(units.size()-1);
        if (!invoke(sources[i],sources[i+1],moved)) throw std::runtime_error("measured FIFO refused");
        const Word checksum=moved+out[0].pts+out[1].pts+out[0].data[0]+out[1].size;
        mkv_move(&sources[i],&out[0]);
        mkv_move(&sources[i+1],&out[1]);
        return checksum;
    });
    for (auto &p : sources) mkv_drop(p.buf);
    return result;
}
