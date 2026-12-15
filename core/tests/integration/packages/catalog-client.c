/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <assert.h>
#include <string.h>

#define SPELL(name, ...) #name,
#define TABLE(name, macro, rows, columns) \
    static const char *const names_##macro[rows] = { macro(SPELL) }; \
    static const char family_##macro[] = #name; \
    enum { columns_##macro = columns };
#define VIVE_CODE_TABLES(tables) tables(TABLE)
#include "tags.h"
#undef VIVE_CODE_TABLES

#define SAMPLE(name, id, a, b, note) {a, b},
static const struct { float gain; double delay; } values[] = { VIVE_CODES_SAMPLE(SAMPLE) };
enum Kind { VIVE_MEMBERS(KIND) };
enum Limit { VIVE_MEMBERS(LIMIT) };
enum IOResult { VIVE_MEMBERS(IO_ITEM_RESULT) };
static const char *const names[] = { VIVE_NAMES(KIND) };
static const char *const dark[] = { VIVE_VALUES(COLOR_DARK) };

#define PAIR(name, index, group, id, label) {group, id},
static const int colors[][2] = { VIVE_CODES_INDEX(PAIR) };
#define COLOR_LABEL(name, index, group, id, label) label,
static const char *const labels[] = { VIVE_CODES_INDEX(COLOR_LABEL) };
#define ROW(name, id, kind, fallback, label) {kind, fallback, label},
static const struct { int kind, fallback; const char *label; } channels[] = { VIVE_CODES_CHANNEL(ROW) };

static void check_samples(void) {
    const uint32_t gains[] = {0x80000000, 0x3f800001, 0x7f800000, 0x5a800001,
                              0x3f800000, 0xbf800002, 0x80000000};
    const uint64_t delays[] = {0x8000000000000001, 0xbff0000000000001, 0x8000000000000000, 0xc030000000000000,
                               0x3ff0000000000000, 0xbff0000000000002, 0x3fd5555555555555};
    const unsigned count = sizeof gains / sizeof *gains;
    assert(sizeof names_VIVE_CODES_SAMPLE / sizeof *names_VIVE_CODES_SAMPLE == count);
    for (unsigned i = 0; i < count; ++i) {
        uint32_t gain;
        uint64_t delay, a, b;
        memcpy(&gain, &values[i].gain, sizeof gain);
        memcpy(&delay, &values[i].delay, sizeof delay);
        assert(gain == gains[i] && delay == delays[i]);
        assert(vive_sample(i, &a, &b) && a == gain && b == delay);
    }
    uint64_t a = 1, b = 2;
    assert(!vive_sample(count, &a, &b) && a == 1 && b == 2);
}

static void check_kinds(void) {
    uint64_t n;
    assert(Large == 34 && MultiwordTestCode == 65536);
    assert(Low == 0 && Floor == 1);
    assert(IoEnd == 17 && !strcmp(family_VIVE_CODES_IO_ITEM_RESULT, "io-ITEM-result"));
    assert(!strcmp(names_VIVE_CODES_KIND[2], "Small"));
    assert(!strcmp(names[2], "Small") && !strcmp(names[3], "Large"));
    assert(vive_known(Large, &n) && n);
    assert(vive_known(32, &n) && !n);
    assert(vive_subset(Large, &n) && n);
    assert(vive_subset(ITEM, &n) && n);
    assert(vive_subset(Small, &n) && !n);
    assert(vive_subset(UINT64_MAX, &n) && !n);

    #define READ(name, id) assert(vive_read((const uint8_t *)#name, sizeof(#name) - 1, &n) && n == id);
    VIVE_CODES_KIND(READ)
    #define ROUNDTRIP(name, id) assert(vive_spell(id, &n) && n == id);
    VIVE_CODES_KIND(ROUNDTRIP)
    uint64_t index = 0;
    #define RANK(name, id) assert(vive_rank(id, &n) && n == index++);
    VIVE_CODES_KIND(RANK)
    const uint8_t *name = (const uint8_t *)" MultiwordTestCode" + 1;
    assert(vive_read(name, 17, &n) && n == MultiwordTestCode);

    n = 17;
    assert(!vive_spell(32, &n) && n == 17);
    assert(!vive_spell(UINT64_MAX, &n) && n == 17);
    assert(!vive_read(name, 0, &n) && n == 17);
    assert(!vive_read(name, 16, &n) && n == 17);
    assert(!vive_read((const uint8_t *)"MultiwordTestCade", 17, &n) && n == 17);
    assert(!vive_read((const uint8_t *)"S\0all", 5, &n) && n == 17);
    assert(vive_size(Large, &n) && n == 8);
    assert(vive_size(ITEM, &n) && n == 4);
}

int main(int argc, char **argv) {
    uint64_t n;
    assert(columns_VIVE_CODES_KIND == 0 && columns_VIVE_CODES_COLOR_DARK == 1 && columns_VIVE_CODES_SAMPLE == 3);
    assert(argc == 3 && !strcmp(labels[2], argv[1]));
    assert(vive_color((const uint8_t *)argv[1], strlen(argv[1]), &n) && n == 2);
    assert(!vive_color((const uint8_t *)argv[2], strlen(argv[2]), &n));
    assert(vive_replay(&n) && n == 3334);
    assert(!strcmp(dark[0], "sky") && !strcmp(dark[1], "ink"));
    assert(colors[0][0] == 3 && colors[0][1] == 1 && colors[2][0] == 17);
    assert(channels[0].fallback == Other && channels[1].fallback == Other);
    const unsigned char *label = (const unsigned char *)channels[1].label;
    assert(label[0] == 255 && label[1] == 'A' && label[2] == 0 && label[3] == '7');
    assert(vive_route(label, 4, &n) && n == Large && n == channels[1].kind);
    assert(!vive_route((const uint8_t *)"Second", 6, &n) && n == Large);
    check_samples();
    check_kinds();
    return 0;
}
