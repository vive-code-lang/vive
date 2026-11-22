// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

using Text = std::string_view;

struct Rows {
    std::array<char, 61*1024> buf;
    size_t used = 0, column = 0;
    void flush() {
        fwrite(buf.data(), 1, used, stdout);
        used = 0;
    }
    void put(char c) {
        buf[used++] = c;
        if (++column == 60) {
            buf[used++] = '\n';
            column = 0;
            if (used == buf.size()) flush();
        }
    }
    void end() {
        if (column) buf[used++] = '\n';
        column = 0;
        flush();
    }
};

void fasta(size_t n) {
    Text alu = "GGCCGGGCGCGGTGGCTCACGCCTGTAATCCCAGCACTTTGGGAGGCCGAGGCGGGCGGATCACCTGAGGTCAGGAGTTCGAGACCAGCCTGGCCAACATGGTGAAACCCCGTCTCTACTAAAAATACAAAAATTAGCCGGGCGTGGTGGCGCGCGCCTGTAATCCCAGCTACTCGGGAGGCTGAGGCAGGAGAATCGCTTGAACCCGGGAGGCGGAGGTTGCAGTGAGCCGAGATCGCGCCACTGCACTCCAGCCTGGGCGACAGAGCGAGACTCCGTCTCAAAAA";
    Rows rows;
    puts(">ONE Homo sapiens alu");
    size_t j = 0;
    for (size_t i = 0; i < 2*n; ++i) {
        rows.put(alu[j]);
        if (++j == alu.size()) j = 0;
    }
    rows.end();
    unsigned seed = 42;
    auto random = [&](Text alphabet, std::vector<double> p, size_t count) {
        std::partial_sum(p.begin(), p.end(), p.begin());
        for (size_t i = 0; i < count; ++i) {
            seed = (seed * 3877 + 29573) % 139968;
            double sample = seed / 139968.;
            size_t k = 0;
            while (p[k] <= sample) ++k;
            rows.put(alphabet[k]);
        }
        rows.end();
    };
    puts(">TWO IUB ambiguity codes");
    random("acgtBDHKMNRSVWY", {.27,.12,.12,.27,.02,.02,.02,.02,.02,.02,.02,.02,.02,.02,.02}, 3*n);
    puts(">THREE Homo sapiens frequency");
    random("acgt", {.3029549426680,.1979883004921,.1975473066391,.3015094502008}, 5*n);
}

template<class Visit>
void records(Text data, Visit visit) {
    while (!data.empty()) {
        size_t eol = data.find('\n');
        size_t header = eol == Text::npos ? data.size() : eol + 1;
        size_t next = std::min(data.find('>', header), data.size());
        visit(data.substr(0,header), data.substr(header,next-header));
        data.remove_prefix(next);
    }
}

void reverse(Text data) {
    Rows rows;
    records(data, [&](Text header, Text body) {
        fwrite(header.data(), 1, header.size(), stdout);
        for (auto p = body.rbegin(); p != body.rend(); ++p)
            if (*p != '\n' && *p != '\r') rows.put("?TVGHEFCDIJMLKNOPQYSAABWXRZ"[*p & 31]);
        rows.end();
    });
}

using Keys = std::vector<uint8_t>;
using Counts = std::unordered_map<uint64_t,uint64_t>;

uint8_t digit(char base) {
    switch (base & 31) {
        case 1: return 0; case 3: return 1; case 7: return 2; case 20: return 3;
        default: abort();
    }
}

void tally(Counts& m, const Keys& bases, size_t k, size_t frame) {
    for (size_t i = frame; i + k <= bases.size(); i += k) {
        uint64_t key = 0;
        for (size_t j = 0; j < k; ++j) key = key*4 + bases[i+j];
        ++m[key];
    }
}

Counts histogram(const Keys& s, size_t k) {
    Counts result;
    for (size_t f = 0; f < k; ++f) tally(result,s,k,f);
    return result;
}

void nucleotide(Text data) {
    Keys s;
    records(data, [&](Text header, Text body) {
        if (header.substr(0,header.find_first_of(" \t\r\n")) != ">THREE") return;
        s.reserve(body.size());
        for (char c : body) if (c != '\n' && c != '\r') s.push_back(digit(c));
    });
    for (int k : {1,2}) {
        auto m = histogram(s,k);
        std::vector<std::pair<uint64_t,uint64_t>> v(m.begin(),m.end());
        std::sort(v.begin(),v.end(),[](auto a, auto b) {
            return a.second == b.second ? a.first < b.first : a.second > b.second;
        });
        for (auto [code, hits] : v) {
            if (k == 2) putchar("ACGT"[code>>2]);
            putchar("ACGT"[code&3]);
            printf(" %.3f\n", hits*100./(s.size()-k+1));
        }
        puts("");
    }
    for (Text q : {"GGT","GGTA","GGTATT","GGTATTTTAATT","GGTATTTTAATTTATAGT"}) {
        auto m = histogram(s,q.size());
        uint64_t key = 0;
        for (char c : q) key = 4*key + digit(c);
        auto pos = m.find(key);
        auto hits = pos == m.end() ? 0 : pos->second;
        printf("%llu\t%s\n", (unsigned long long)hits, q.data());
    }
}

// One bit per regex position. A gap between alternatives prevents
// transitions from the end of one alternative to the start of another.
struct Regex {
    std::array<uint64_t,256> mask{};
    uint64_t starts = 1, ends = 0, stars = 0;

    explicit Regex(Text pattern) {
        uint64_t bit = 1;
        for (size_t i = 0; i < pattern.size(); bit <<= 1) {
            char c = pattern[i++];
            if (c == '|') {
                ends |= bit;
                starts |= bit << 1;
                continue;
            }
            if (c == '.') {
                for (int b = 0; b < 256; ++b) if (b != '\n') mask[b] |= bit;
            } else if (c == '[') {
                bool exclude = pattern[i] == '^';
                i += exclude;
                auto j = pattern.find(']',i);
                auto members = pattern.substr(i,j-i);
                for (int b = 0; b < 256; ++b)
                    if ((members.find(char(b)) != Text::npos) != exclude) mask[b] |= bit;
                i = j + 1;
            } else {
                if (c == '\\') c = pattern[i++];
                mask[(unsigned char)c] |= bit;
            }
            if (i < pattern.size() && pattern[i] == '*') { stars |= bit; ++i; }
        }
        ends |= bit;
    }

    size_t count(Text text) const {
        uint64_t active = 0;
        size_t hits = 0;
        for (unsigned char c : text) {
            active = ((active | starts) & mask[c]) << 1;
            if (active & ends) { ++hits; active = 0; }
        }
        return hits;
    }

    std::string replace(Text text, Text value) const {
        std::string result;
        result.reserve(text.size());
        size_t first = 0, i = 0;
        while (i < text.size()) {
            size_t end = i;
            uint64_t active = starts;
            for (size_t j = i; active && j < text.size(); ++j) {
                uint64_t hit = active & mask[(unsigned char)text[j]];
                active = (hit << 1) | (hit & stars);
                active |= (active & stars) << 1;
                if (active & ends) end = j+1;
            }
            if (end == i) { ++i; continue; }
            result.append(text.substr(first,i-first)).append(value);
            first = i = end;
        }
        result.append(text.substr(first));
        return result;
    }
};

void redux(Text input) {
    std::string data = Regex(">.*\n|\n").replace(input,"");
    size_t clean = data.size();
    for (auto pattern : {"agggtaaa|tttaccct","[cgt]gggtaaa|tttaccc[acg]",
        "a[act]ggtaaa|tttacc[agt]t","ag[act]gtaaa|tttac[agt]ct","agg[act]taaa|ttta[agt]cct",
        "aggg[acg]aaa|ttt[cgt]ccct","agggt[cgt]aa|tt[acg]accct","agggta[cgt]a|t[acg]taccct",
        "agggtaa[cgt]|[acg]ttaccct"}) {
        printf("%s %zu\n", pattern, Regex(pattern).count(data));
    }
    const std::pair<Text,Text> rules[] = {{"tHa[Nt]","<4>"},{"aND|caN|Ha[DS]|WaS","<3>"},
        {"a[NSt]|BY","<2>"},{"<[^>]*>","|"},{"\\|[^|][^|]*\\|","-"}};
    for (auto [pattern,value] : rules) data = Regex(pattern).replace(data,value);
    printf("\n%zu\n%zu\n%zu\n", input.size(), clean, data.size());
}

void dna(const std::string& name, size_t n) {
    if (name == "fasta") return fasta(n);
    std::string data;
    char buf[65536];
    while (size_t count = fread(buf,1,sizeof buf,stdin)) data.append(buf,count);
    if (name == "k-nucleotide") nucleotide(data);
    else if (name == "reverse-complement") reverse(data);
    else if (name == "regex-redux") redux(data);
    else abort();
}
