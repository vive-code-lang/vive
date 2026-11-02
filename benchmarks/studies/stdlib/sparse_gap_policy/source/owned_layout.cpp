#include "controls.cpp"
#include <span>

struct SizedOwner {
    std::unique_ptr<Word[]> data;
    std::size_t len = 0;

    explicit operator bool() const { return bool(data); }
    std::span<const Word> operator*() const { return {data.get(),len}; }
    void reset() { data.reset(); len = 0; }
};

static SizedOwner make_owner(Word i) {
    auto data = std::make_unique_for_overwrite<Word[]>(2);
    data[0] = i + 11;
    data[1] = i ^ 90;
    return {std::move(data),2};
}
static Word fold_owner(Word h, std::span<const Word> view) {
    return (h + view[0]) * 33 + view[1];
}
extern "C" bool cpp_sized(Word n, Word stride, Word cut, Word extra, Word* out) {
    return gap<SizedOwner>(n,stride,cut,extra,out,make_owner,fold_owner);
}
extern "C" bool cpp_optional_sized(Word n, Word stride, Word cut, Word extra, Word* out) {
    return gap<std::optional<SizedOwner>>(n,stride,cut,extra,out,make_owner,
        [](Word h, const SizedOwner& owner){return fold_owner(h,*owner);});
}
extern "C" void storage_widths(std::size_t *out) {
    out[0]=sizeof(std::unique_ptr<std::array<Word,2>>);
    out[1]=sizeof(SizedOwner);
    out[2]=sizeof(std::optional<SizedOwner>);
}
