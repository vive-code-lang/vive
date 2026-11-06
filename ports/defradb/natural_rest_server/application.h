// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_DEFRADB_REST_APPLICATION_H
#define VIVE_DEFRADB_REST_APPLICATION_H
#include "registry.h"
#include "../bootstrap_typed_client/canonical_session.h"
#include <stdio.h>
#include <sys/types.h>

struct application {
    struct registry registry;
    struct collection fixed;
    struct canonical_session *session;
    const struct collection *active;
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

bool rest_exchange(struct canonical_session *, const uint8_t *, size_t, struct frame *);
bool rest_current_view(struct canonical_session *, const uint8_t *, bool, struct frame *);
bool rest_activate_collection(struct application *, const struct collection *);
bool rest_graphql_request(struct application *, const uint8_t *, size_t, struct reply *);
#endif
