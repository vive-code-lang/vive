// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#include "counter_command.h"
#include "store.h"
#include <stdio.h>
#include <string.h>

struct input_block { uint8_t cid[36], body[384]; };

static bool read_file(const char *path, uint8_t *out, size_t cap, size_t *size) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror(path); return false; }
    *size = fread(out, 1, cap, f);
    bool ok = fgetc(f) == EOF && !ferror(f);
    return fclose(f) == 0 && ok;
}

static bool block(char **paths, struct input_block *input, struct natural_block *out) {
    if (!strcmp(paths[0], "-")) return !strcmp(paths[1], "-");
    size_t n, size;
    if (!read_file(paths[0], input->cid, sizeof input->cid, &n) || n != sizeof input->cid ||
        !read_file(paths[1], input->body, sizeof input->body, &size) || !size) return false;
    *out = (struct natural_block){input->cid,input->body,size};
    return true;
}

int natural_counter_command(const char *path, int argc, char **argv) {
    struct natural_counter_batch b = {0};
    struct input_block inputs[3];
    bool query = argc == 2 && !strcmp(argv[0],"pn-state") && strlen(argv[1]) == 40;
    if (argc == 9 && !strcmp(argv[0],"pn-seed") && strlen(argv[1]) == 59) {
        b.kind = NATURAL_PN_SEED;
        b.version = (const uint8_t *)argv[1];
        b.name = (const uint8_t *)argv[2];
        b.name_size = strlen(argv[2]);
        if (!block(argv+3,inputs,&b.root) || !block(argv+5,inputs+1,&b.field) ||
            !block(argv+7,inputs+2,&b.other)) return 2;
    } else if (argc == 6 && !strcmp(argv[0],"pn-receive") && strlen(argv[1]) == 40) {
        b.kind = NATURAL_PN_RECEIVE;
        b.docid = (const uint8_t *)argv[1];
        if (!block(argv+2,inputs,&b.field) || !block(argv+4,inputs+1,&b.root)) return 2;
    } else if (!query) {
        fputs("usage: typed-client --canonical FILE pn-seed VERSION NAME ROOT.cid ROOT.cbor "
              "FIELD.cid|- FIELD.cbor|- OTHER.cid|- OTHER.cbor|-\n"
              "       typed-client --canonical FILE pn-receive DOCID FIELD.cid FIELD.cbor ROOT.cid ROOT.cbor\n"
              "       typed-client --canonical FILE pn-state DOCID\n", stderr);
        return 2;
    }
    if (!natural_store_open(path)) return 1;
    struct natural_counter_receipt receipt;
    enum natural_counter_decision result = query
        ? (natural_store_counter_state((const uint8_t *)argv[1], &receipt) ? PN_APPLIED : PN_MISSING)
        : natural_store_counter_commit(&b, &receipt);
    if (!natural_store_close() || result == PN_IO) return 1;
    if (result > PN_REPEAT) { fprintf(stderr,"refused %u\n", (unsigned)result); return 3; }
    if (fwrite(receipt.state,1,sizeof receipt.state,stdout) != sizeof receipt.state ||
        fflush(stdout) != 0) return 1;
    fprintf(stderr,"%s %zu\n",query ? "state" : result == PN_REPEAT ? "repeat" : "applied",receipt.ordinal);
    return 0;
}
