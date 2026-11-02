#include "text.hpp"
#include <optional>
#include <unicode/utf16.h>
#include <unicode/utf8.h>

static std::optional<std::string> decode(std::u16string_view input, bool lossy) {
    std::string text;
    for (std::size_t pos=0; pos<input.size();) {
        UChar32 scalar;
        U16_NEXT(input.data(),pos,input.size(),scalar);
        if (U_IS_SURROGATE(scalar)) {
            if (!lossy) return std::nullopt;
            scalar=0xfffd;
        }
        Byte encoded[4];
        unsigned count=0;
        U8_APPEND_UNSAFE(encoded,count,scalar);
        text.append(reinterpret_cast<const char *>(encoded),count);
    }
    return text;
}

static Word encode(std::string_view text) {
    Word hash=1;
    for (std::size_t pos=0; pos<text.size();) {
        UChar32 scalar;
        U8_NEXT_UNSAFE(text.data(),pos,scalar);
        if (scalar<=0xffff) hash=hash*33+scalar;
        else {
            hash=hash*33+U16_LEAD(scalar);
            hash=hash*33+U16_TRAIL(scalar);
        }
    }
    return hash;
}

extern "C" bool vive_text_utf16_conversion(Word n, Word shape, Word mode, Word *out) {
    if (mode >= UINT64_MAX-1) return vive_text_elapsed(mode,out);
    std::u16string input;
    input.reserve(n);
    for (Word i=0;i<n;++i) {
        Word base=shape==0?32:shape==1?2048:shape==2?(i%2?56320:55296):(i+1==n?55296:32);
        input.push_back(static_cast<char16_t>(base+i%64));
    }
    if (mode==2) {
        auto text=decode(input,true);
        text_mark(1);
        *out=encode(*text);
        text_mark(2);
    } else {
        text_mark(1);
        auto text=decode(input,mode!=0);
        text_mark(2);
        *out=text?text_digest(*text):17;
    }
    return true;
}
