vdb_client := $(dir $(lastword $(MAKEFILE_LIST)))client.c
vdb_entries := sao_copy_ctb_to_hv sao_filter deblock_bs deblock_vertical deblock_horizontal alf_copy_ctu_to_hv alf_filter lmcs_filter
vdb_renames := $(foreach f,$(vdb_entries),-Dff_vvc_$(f)=stock_ff_vvc_$(f))

vvc-deblock-control-client: $(vdb_client) $(STOCK_SOURCE)/libavcodec/vvc/filter.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(STOCK_SOURCE)" $(vdb_renames) -c "$(STOCK_SOURCE)/libavcodec/vvc/filter.c" -o vvc-deblock-control-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$<" -o vvc-deblock-control-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-deblock-control-stock.o vvc-deblock-control-client.o $(FF_EXTRALIBS))
