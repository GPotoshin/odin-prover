package package_variables

@(private = "file") mine: int

// @Verif ensures mine == 2
two :: proc() { mine = 2 }

// @Verif ensures number == 3
in_another_file :: proc() { number = 3 }
