package package_variables

@(private = "file") mine: int

// @Verif ensures mine == 2
two :: proc() { mine = 2 }

// @Verif ensures mine == 2
mine_wrong :: proc() { two(); one_in_this_file(); mine += 1 }
