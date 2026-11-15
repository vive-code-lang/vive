#include "vive_entry.h"
#include <inttypes.h>
#include <stdio.h>

int main(void) {
    uint64_t parents, availability, root, depth, fuel, tag, value;
    int fields;
    while ((fields = scanf("%"SCNu64 " %"SCNu64 " %"SCNu64 " %"SCNu64 " %"SCNu64 " %"SCNu64 " %"SCNu64,
                 &parents, &availability, &root, &depth, &fuel, &tag, &value)) == 7) {
        struct vive_entry_result got = vive_entry(parents, availability, root, depth, fuel);
        if (!got.ok || got.out_v0 != tag || got.out_v1 != value) {
            fprintf(stderr, "history parents=%"PRIu64 " availability=%"PRIu64 " root=%"PRIu64
                    " depth=%"PRIu64 " fuel=%"PRIu64 ": returned=%d",
                    parents, availability, root, depth, fuel, (int)got.ok);
            if (got.ok)
                fprintf(stderr, " tag=%"PRIu64 " value=%"PRIu64, got.out_v0, got.out_v1);
            fprintf(stderr, ", expected tag=%"PRIu64 " value=%"PRIu64 "\n", tag, value);
            return 1;
        }
    }
    return fields != EOF || ferror(stdin);
}
