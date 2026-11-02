#include "text_corpus.hpp"
#include <string>
#include <utility>
using namespace primitive;

namespace {
struct SplitFixture {
    std::string body, needle;
    std::size_t text_offset = 3, pattern_offset = 1;
    Word op;
    std::vector<std::pair<std::size_t, std::size_t>> parts;
};

SplitFixture split_fixture(std::string_view method, std::string_view corpus) {
    SplitFixture f;
    f.op = method == "rsplit" ? 8 : method == "split-terminator" ? 11 : 12;
    std::vector<std::size_t> hits;
    if (corpus == "unicode-empty") {
        f.text_offset = 5;
        f.pattern_offset = 2;
        for (std::size_t start = 0; start < 4090; start += 10) {
            f.body += "aé中🙂";
            for (std::size_t offset : {0, 1, 3, 6}) hits.push_back(start + offset);
        }
        hits.push_back(f.body.size());
    } else if (corpus == "periodic-hit") {
        f.body.assign(8192, 'a');
        f.needle = "a";
        for (std::size_t i = 0; i < f.body.size(); ++i) hits.push_back(i);
    } else if (corpus == "overlap") {
        f.body.resize(8192);
        for (std::size_t i = 0; i < f.body.size(); ++i) f.body[i] = 'a' + i % 2;
        f.needle = "aba";
        // With 8,192 alternating bytes, greedy matching in either direction picks 0, 4, ..., 8,188.
        for (std::size_t i = 0; i + f.needle.size() <= f.body.size(); i += 4) hits.push_back(i);
    } else {
        f.body.resize(65536);
        for (std::size_t i = 0; i < f.body.size(); ++i) f.body[i] = 'A' + (i * 31 + 7) % 23;
        f.needle = "01";
        if (corpus == "late") {
            auto hit = f.body.size() - f.needle.size();
            f.body.replace(hit, f.needle.size(), f.needle);
            hits.push_back(hit);
        } else {
            f.text_offset = 7;
            f.pattern_offset = 4;
        }
    }
    std::size_t start = 0;
    for (auto hit : hits) {
        f.parts.emplace_back(start, hit);
        start = hit + f.needle.size();
    }
    if (f.op == 8 || start < f.body.size()) f.parts.emplace_back(start, f.body.size());
    if (f.op != 11) std::reverse(f.parts.begin(), f.parts.end());
    return f;
}
}

bench::Sample bench::exercise(void *symbol, const Settings &settings) {
    using Search = bool (*)(const Byte *, std::size_t, const Byte *, std::size_t, Byte *,
                            std::size_t, Word, Word, Word, Word, Word, Word *);
    auto search = reinterpret_cast<Search>(symbol);
    auto shape = settings.shape;
    std::string body(text_size, 'a'+settings.seed%13), needle = "XY";
    std::vector<std::size_t> hits;
    std::size_t text_offset = 3, pattern_offset = 1;
    std::vector<std::pair<std::size_t, std::size_t>> split_parts;
    const auto slash = shape.find('/');
    Word op = 0;
    if (slash != shape.npos) {
        auto f = split_fixture(shape.substr(0, slash), shape.substr(slash + 1));
        body = std::move(f.body);
        needle = std::move(f.needle);
        text_offset = f.text_offset;
        pattern_offset = f.pattern_offset;
        op = f.op;
        split_parts = std::move(f.parts);
    } else if (shape == "find-late-two") hits = {body.size()-2};
    else if (shape == "rfind-early-long") { needle.assign(31, 'Q'); hits = {3}; op = 1; }
    else if (shape == "find-periodic-miss") { body.assign(text_size, 'a'); needle = std::string(31,'a')+"b"; }
    else if (shape == "find-periodic-both-present") {
        needle.resize(31);
        for (std::size_t i = 0; i < body.size(); ++i) body[i] = 'a'+i%2;
        for (std::size_t i = 0; i < needle.size(); ++i) needle[i] = 'a'+i%2;
        needle[needle.size()/2] = needle[needle.size()/2-1];
    } else if (shape == "split-dense-byte" || shape == "split-dense-two") {
        needle = shape == "split-dense-byte" ? "X" : "XY";
        for (std::size_t i = 1; i+needle.size() < body.size(); i += needle.size()+1) hits.push_back(i);
        op = 7+(255<<3);
    }
    else if (shape == "contains-unicode") { needle = "星é"; hits = {101}; op = 2; }
    else if (shape == "matches-empty-unicode") {
        auto text = text_corpus("mixed", settings.seed);
        body.assign(reinterpret_cast<const char *>(text.data()), text_size);
        needle.clear();
        for (auto s : text.scalars) hits.push_back(s.offset);
        hits.push_back(text_size);
        op = 5;
    } else {
        hits = {13,67,118,203};
        if (shape == "split-once") op = 3;
        else if (shape == "rsplit-once") op = 4;
        else if (shape == "matches") op = 5;
        else if (shape == "rmatches") op = 6;
        else if (shape == "splitn") op = 7+2+(3<<3);
        else if (shape == "rsplitn") op = 7+3+(3<<3);
        else op = 7+6+(255<<3);
    }
    for (auto index : hits) body.replace(index, needle.size(), needle);
    const std::string raw = std::string(text_offset, '#') + body + (slash == shape.npos ? "!" : "");
    const std::string pattern = std::string(pattern_offset, '_') + needle + "!";
    const auto room = 16 * (body.size() + 1) + (slash == shape.npos ? 65 : 16);
    std::vector<Byte> expected(room, 0xa5), output = expected;
    Word digest = 0;
    std::size_t cursor = 0;
    auto word = [&](Word value) {
        for (unsigned b = 0; b < 8; ++b) expected[cursor++] = value >> (8*b);
    };
    auto segment = [&](std::size_t first, std::size_t last) {
        const Word length = last-first;
        digest = digest*257 + length + 1;
        word(length);
        std::copy_n(body.begin()+first, length, expected.begin()+cursor);
        cursor += length;
    };
    if (slash != shape.npos) {
        for (auto [first, last] : split_parts) segment(first, last);
    } else if (op < 5 && !hits.empty()) {
        auto hit = (op == 1 || op == 4) ? hits.back() : hits.front();
        digest = op == 2 ? 1 : hit+1;
        if (op == 3 || op == 4) {
            std::string rest = body.substr(0,hit) + body.substr(hit+needle.size());
            std::copy(rest.begin(), rest.end(), expected.begin()+64);
        }
    } else if (op == 5 || op == 6) {
        if (op == 6) std::reverse(hits.begin(),hits.end());
        for (auto hit : hits) {
            digest = (digest*257 + hit)*257 + needle.size()+1;
            word(hit); word(needle.size());
        }
    } else if (shape == "splitn") {
        segment(0,hits[0]); segment(hits[0]+needle.size(),hits[1]);
        segment(hits[1]+needle.size(),body.size());
    } else if (shape == "rsplitn") {
        segment(hits[3]+needle.size(),body.size()); segment(hits[2]+needle.size(),hits[3]);
        segment(0,hits[2]);
    } else if (shape == "split-dense-byte" || shape == "split-dense-two") {
        std::size_t first = 0;
        for (auto hit : hits) { segment(first,hit); first = hit+needle.size(); }
        segment(first,body.size());
    } else if (shape == "split-inclusive") {
        std::size_t first = 0;
        for (auto hit : hits) { segment(first,hit+needle.size()); first = hit+needle.size(); }
        segment(first,body.size());
    }
    Word result = 0;
    auto call = [&] {
        return search(reinterpret_cast<const Byte *>(raw.data()),raw.size(),
                      reinterpret_cast<const Byte *>(pattern.data()),pattern.size(),output.data(),output.size(),
                      text_offset,text_offset+body.size(),pattern_offset,pattern_offset+needle.size(),op,&result);
    };
    require(call() && result == digest && expected == output, "literal search/split result frame");
    return measure(settings, [&](Word) { call(); return result + output[0]; });
}
