// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
#ifndef VIVE_DEFRADB_REST_REGISTRY_H
#define VIVE_DEFRADB_REST_REGISTRY_H
#include "../natural_collection_metadata/metadata.h"
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

struct schema {
    uint8_t sdl[4097], bind[129], name[32];
    size_t sdl_size, bind_size, name_size;
    uint64_t version_prefix;
};
struct collection {
    struct schema schema;
    uint8_t metadata[NATURAL_COLLECTION_METADATA_BYTES];
    uint64_t metadata_size;
    char *store;
    struct collection *next;
};
struct registry_member {
    const struct schema *schema;
    const uint8_t *metadata;
    size_t metadata_size;
};
struct registry {
    const char *path;
    int fd;
    struct collection *first;
};

typedef bool (*registry_check_store)(const char *client, const char *store,
                                     const struct schema *schema, bool create);

bool registry_read_metadata(struct collection *entry);
bool rest_read_schema(const char *path, struct schema *schema);
bool registry_open(struct registry *registry, const char *path, const char *client,
                   registry_check_store check_store);
void registry_close(struct registry *registry);
struct collection *registry_find(struct registry *registry, const uint8_t *name, size_t length);
// Publish the checked members together. One member keeps the ordinary directory layout.
bool registry_create_many(struct registry *registry, const struct registry_member *members,
                          size_t count, const char *client, registry_check_store check_store);
bool registry_create(struct registry *registry, const struct schema *schema, const char *client,
                     registry_check_store check_store, const uint8_t *metadata, size_t metadata_size);
#endif
