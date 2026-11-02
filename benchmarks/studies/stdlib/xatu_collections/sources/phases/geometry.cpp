#include <cstdint>
#include <unordered_map>
#include <vector>
extern "C" bool map_phase_mark(std::uint64_t edge);
using Word = std::uint64_t;
extern "C" void probe_begin(Word);
extern "C" void probe_touch();
extern "C" void probe_end();
static Word make_key(Word x){return x;}

extern "C" bool vive_map_phases(Word count, Word batch, Word salt, Word reserve, Word *out) {
    std::vector<std::unordered_map<Word, Word>> tables(batch);
    if (reserve)
        for (auto &table : tables) table.reserve(reserve);
    map_phase_mark(1);
    for (Word j = 0; j < batch; ++j) {
        auto &table = tables[j];
        Word base = salt + (j & 255);
        for (Word i = 0; i < count; ++i) table.emplace(make_key(base + i), make_key(base + i) ^ 90);
    }
    map_phase_mark(2);
    Word h = 7;
    map_phase_mark(3);
    for (Word j = 0; j < batch; ++j) {
        auto &table = tables[j];
        Word base = salt + (j & 255);
        for (Word i = 0; i < count; ++i) {
            Word key=make_key(base+i); auto it=table.find(key);
            auto bucket=table.bucket(key); probe_begin(table.bucket_count());
            for(auto p=table.begin(bucket);p!=table.end(bucket);++p){probe_touch();if(p->first==key)break;}probe_end();
            if (it == table.end()) return false;
            h = h * 33 + it->second;
        }
    }
    map_phase_mark(4);
    map_phase_mark(5);
    std::vector<std::unordered_map<Word, Word>>().swap(tables);
    map_phase_mark(6);
    *out = h;
    return true;
}
