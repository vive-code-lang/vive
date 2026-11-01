/* Appended to the generated translation unit so the benchmark calls the same
   internal procedure as the checked source. Owners are nonoverlapping. */
bool transform(uint64_t *dst, size_t d, const uint64_t *src, size_t s,
               uint64_t request, uint64_t out[3]) {
    struct vive_row rows[BENCH_SLOTS] = {0};
    rows[0].v.owner.cells = dst;
    rows[0].v.owner.length = d;
    rows[1].v.owner.cells = (uint64_t *)src;
    rows[1].v.owner.length = s;
    uint64_t words[BENCH_SLOTS] = {[2] = request};
    bool ok = bench_frame(rows, words);
    memcpy(out, words + 3, 3 * sizeof *out);
    return ok;
}
