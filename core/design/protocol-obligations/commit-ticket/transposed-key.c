#include <assert.h>
#include <inttypes.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

extern bool vive_drive_commit(uint64_t, uint64_t, uint64_t, uint64_t *, uint64_t *, uint64_t *);
static uint64_t physical, seen_site, seen_serial;
static unsigned issues, observations;

/* Both ordered keys exist. Read and write reopen each key's own local file. */
static const char *file(uint64_t site, uint64_t serial) {
    if (site == 1 && serial == 7) return "site1-request7";
    assert(site == 7 && serial == 1);
    return "site7-request1";
}

static void put(uint64_t site, uint64_t serial, uint64_t value) {
    FILE *f = fopen(file(site, serial), "wb");
    assert(f && fwrite(&value, sizeof value, 1, f) == 1 && fclose(f) == 0);
}

static uint64_t get(uint64_t site, uint64_t serial) {
    uint64_t value;
    FILE *f = fopen(file(site, serial), "rb");
    assert(f && fread(&value, sizeof value, 1, f) == 1 && fclose(f) == 0);
    return value;
}

bool ct_begin(uint64_t s, uint64_t n) { return s == 1 && n == 7; }
bool ct_prepare(uint64_t s, uint64_t n) { return ct_begin(s, n); }
bool ct_abort(uint64_t s, uint64_t n) { (void)s; (void)n; abort(); }
bool ct_delegate(uint64_t s, uint64_t n) { (void)s; (void)n; abort(); }

bool ct_write(uint64_t s, uint64_t n) {
    assert(ct_begin(s, n) && ++issues == 1);
    if (physical) put(s, n, 1);
    return false;
}

bool ct_observe(uint64_t s, uint64_t n, uint64_t *applied) {
    if (++observations == 1) {
        seen_site = s;
        seen_serial = n;
        return false;
    }
    assert(observations == 2 && s == seen_site && n == seen_serial);
    *applied = get(s, n);
    return true;
}

int main(int argc, char **argv) {
    assert(argc == 3);
    physical = strtoull(argv[1], NULL, 10);
    bool swapped = atoi(argv[2]) != 0;
    uint64_t site = 53, serial = 53, value = 53;
    put(1, 7, 0);
    put(7, 1, 1 - physical);
    assert(vive_drive_commit(1, 7, 0, &site, &serial, &value));
    assert(issues == 1 && observations == 2 && site == 1 && serial == 7);
    assert(seen_site == (swapped ? 7 : 1) && seen_serial == (swapped ? 1 : 7));
    assert(get(1, 7) == physical && get(7, 1) == 1 - physical);
    assert(value == (swapped ? 1 - physical : physical));
    printf("file_1_7=%" PRIu64 " file_7_1=%" PRIu64 " observed=(%" PRIu64 ",%" PRIu64
           ") receipt=(%" PRIu64 ",%" PRIu64 ",%" PRIu64 ") issues=%u observations=%u\n",
           get(1,7), get(7,1), seen_site, seen_serial, site, serial, value, issues, observations);
}
