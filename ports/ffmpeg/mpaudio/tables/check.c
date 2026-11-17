/* Compare every live entry with the linked FFmpeg decoder's own initialization. */
#include <fenv.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "tables_api.h"

enum { VALUES = 512*16, ESCAPES = 8207*4 };
extern const int8_t ff_table_4_3_exp[ESCAPES];
extern const uint32_t ff_table_4_3_value[ESCAPES];
void oracle_fixed(uint32_t *, uint32_t *, uint32_t *);
void oracle_float(uint32_t *, uint32_t *, uint32_t *);
int oracle_common(void);

static unsigned compare(const char *name, const uint32_t *want,
                        const uint32_t *got, size_t count)
{
    unsigned errors = 0;
    for (size_t i = 0; i < count; i++)
        if (want[i] != got[i]) {
            if (errors < 4)
                fprintf(stderr, "%s[%zu]: %08x != %08x\n", name, i, got[i], want[i]);
            errors++;
        }
    printf("%s %zu entries, %u mismatches\n", name, count, errors);
    return errors;
}

int main(int argc, char **argv)
{
    static const int modes[] = { FE_TONEAREST, FE_TOWARDZERO, FE_UPWARD, FE_DOWNWARD };
    static uint32_t want[VALUES], got[VALUES], w1[512], g1[512], wi[64], gi[64], gm[ESCAPES];
    static uint8_t ge[ESCAPES];
    if (argc != 2) return 2;
    int mode = atoi(argv[1]), big = __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__;
    unsigned errors = 0;
    if (fesetround(modes[mode])) return 2;
    for (int f = 0; f < 2; f++) {
        (f ? oracle_float : oracle_fixed)(want, w1, wi);
        if (!vive_mpa_table_small((uint8_t *)got, sizeof(got), (uint8_t *)g1, sizeof(g1), f, big) ||
            !vive_mpa_table_intensity((uint8_t *)gi, sizeof(gi), f, big)) return 3;
        errors += compare(f ? "float" : "fixed", want, got, VALUES);
        errors += compare("ones", w1, g1, 512);
        errors += compare("intensity", wi, gi, 64);
    }
    if (!vive_mpa_table_escape(ge, sizeof(ge), (uint8_t *)gm, sizeof(gm), big)) return 3;
    errors += compare("mantissas", ff_table_4_3_value, gm, ESCAPES);
    unsigned exponents = 0;
    for (size_t i = 0; i < ESCAPES; i++) if ((uint8_t)ff_table_4_3_exp[i] != ge[i]) exponents++;
    printf("exponents %u entries, %u mismatches\n", ESCAPES, exponents);
    return (errors + exponents + oracle_common()) != 0;
}
