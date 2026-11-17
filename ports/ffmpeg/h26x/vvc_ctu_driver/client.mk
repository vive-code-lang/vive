vvc_ctu_client := $(dir $(lastword $(MAKEFILE_LIST)))client.c
vvc_ctu_api := coding_tree_unit decode_neighbour set_neighbour_available ctu_free_cus get_qPy ep_init_stat_coeff channel_range
vvc_ctu_names := $(foreach n,$(vvc_ctu_api),-Dff_vvc_$(n)=ref_ff_vvc_$(n))

vvc-ctu-client: $(vvc_ctu_client) $(STOCK_SOURCE)/libavcodec/vvc/ctu.c $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H $(vvc_ctu_names) -c "$(STOCK_SOURCE)/libavcodec/vvc/ctu.c" -o vvc-ctu-stock.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -c "$<" -o vvc-ctu-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) vvc-ctu-stock.o vvc-ctu-client.o $(FF_EXTRALIBS))
