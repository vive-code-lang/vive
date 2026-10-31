// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_DEFRADB_REST_APPLICATION_H
#define VIVE_DEFRADB_REST_APPLICATION_H
#include "registry.h"
#include <stdio.h>
#include <sys/types.h>

struct backend {
    pid_t pid;
    FILE *input, *output;
};

struct application {
    struct registry registry;
    struct collection fixed;
    struct backend child;
    const struct collection *active;
    const char *client;
};

enum { RESPONSE_HEADER_ROOM = 127 };
struct reply {
    uint8_t data[NATURAL_COLLECTION_METADATA_BYTES];
    uint8_t *large;
    uint64_t status, size;
};

struct frame {
    uint8_t data[255];
    size_t size;
};

bool rest_backend_exchange(struct backend *, const uint8_t *, size_t, struct frame *);
bool rest_current_view(struct backend *, const uint8_t *, bool, struct frame *);
bool rest_activate_collection(struct application *, const struct collection *);
bool rest_graphql_request(struct application *, const uint8_t *, size_t, struct reply *);
#endif
