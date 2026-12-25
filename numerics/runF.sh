sed -e "s/super().__init__(lm,nb,n,name)/super().__init__(lm,nb,n,'F')/" -e "s/pf4_/pf4F_/g" pf4.py > pf4F.py
