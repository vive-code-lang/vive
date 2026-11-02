/* Capture input and result of the native length generator on a separate run. */
#include <stdio.h>
#include <stdlib.h>

typedef struct HFCapture {
    const uint8_t *lengths;
    const uint64_t *frequencies;
    int symbols, skip_zero;
} HFCapture;

static void hf_save_table(HFCapture *table)
{
    const char *path = getenv("VIVE_HUFF_TABLES");
    if (!path || !hf_top)
        return;
    FILE *file = fopen(path, "ab");
    if (!file)
        abort();
    uint32_t header[] = {table->symbols, table->skip_zero};
    if (fwrite(header, sizeof(header), 1, file) != 1 ||
        fwrite(table->frequencies, sizeof(uint64_t), table->symbols, file) != (size_t)table->symbols ||
        fwrite(table->lengths, 1, table->symbols, file) != (size_t)table->symbols ||
        fclose(file) != 0)
        abort();
}
