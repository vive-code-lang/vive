hdrplus_client := $(dir $(lastword $(MAKEFILE_LIST)))probe.c
hdrplus_renames := -Dav_dynamic_hdr_plus_alloc=stock_hdrplus_alloc \
                   -Dav_dynamic_hdr_plus_create_side_data=stock_hdrplus_side_data \
                   -Dav_dynamic_hdr_plus_from_t35=stock_hdrplus_from \
                   -Dav_dynamic_hdr_plus_to_t35=stock_hdrplus_to

hdrplus-client: $(hdrplus_client) $(HDRPLUS_STOCK_SRC) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" $(hdrplus_renames) -c "$(HDRPLUS_STOCK_SRC)" -o hdrplus-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(hdrplus_client)" -o hdrplus-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) hdrplus-client.o hdrplus-stock.o $(FF_EXTRALIBS))
