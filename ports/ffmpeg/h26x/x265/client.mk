x265_client_src := $(dir $(lastword $(MAKEFILE_LIST)))client.c
x265-public-client: $(x265_client_src) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(x265_client_src)" -o $@.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) $@.o $(FF_EXTRALIBS))
