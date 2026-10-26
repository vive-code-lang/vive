/* Appended to the generated translation unit so the benchmark calls the same
   internal procedure as the checked source. Owners are nonoverlapping. */
bool transform(uint64_t *dst, size_t d, const uint64_t *src, size_t s,
               uint64_t request, uint64_t out[3]) {
    struct vive_row rows[6] = {0};
    for (size_t i = 0; i < 6; ++i) rows[i].bank = i;
    rows[0].next = rows[1].next = 1;
    rows[0].v.owner.cells = dst;
    rows[0].v.owner.length = d;
    rows[1].v.owner.cells = (uint64_t *)src;
    rows[1].v.owner.length = s;
    uint64_t words[6] = {0, 0, request};
    bool ok = procedure_1(rows, words);
    memcpy(out, words + 3, 3 * sizeof *out);
    return ok;
}
