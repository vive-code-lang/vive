#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <memory>
#include <utility>
#include <vector>

using Word = std::uint64_t;

// Like a Rust Box<[u64]>, this owns a pointer and a dynamic length. Moving
// the record transfers the pointer; it does not copy the payload allocation.
struct Record {
    Word tag;
    std::unique_ptr<Word[]> payload;
    std::size_t length;
};

extern "C" bool run_owned_vector(Word n, Word reserved, Word *result) {
    std::vector<Record> records;
    records.reserve(reserved ? std::max<Word>(4, n) : 4);
    for (Word i = 0; i < n; ++i) {
        Record record{i, std::make_unique<Word[]>(2), 2};
        record.payload[0] = i ^ 90;
        record.payload[1] = i + 17;
        records.push_back(std::move(record));
    }
    Word digest = 0;
    for (Word count = n / 2; count; --count) {
        Record record = std::move(records.back());
        records.pop_back();
        if (record.length < 2) std::abort();
        digest = 33 * digest + record.tag;
        digest = 33 * digest + record.payload[0];
        digest = 33 * digest + record.payload[1];
    }
    *result = digest;
    return true;
}
